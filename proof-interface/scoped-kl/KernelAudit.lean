import Lean.Replay
import Lean.Util.FoldConsts

/-!
Recheck selected declarations in an initially empty kernel environment. Imports
are used only as the source of declaration types, bodies and inductive metadata.
Run with the pinned Lean executable and LEAN_PATH pointing at the fresh .oleans:

    lean --run KernelAudit.lean Foundation.MU Edition.RelationalMethod ...

Module ownership comes from imported olean provenance. Each named module is
scanned for local declaration kinds, independently of its #print commands.

Each target is replayed separately. Negative controls directly submit a reference
to each excluded axiom in an environment containing just its type dependencies.
-/
open Lean

namespace MUKernelAudit

abbrev Decls := Std.HashMap Name ConstantInfo

private def forbidden := [`propext, `Classical.choice, `Quot.sound]

private partial def collect (source : Kernel.Environment) (todo : List Name)
    (found : Decls := {}) : IO Decls := do
  match todo with
  | [] => return found
  | n :: rest =>
    if found.contains n then return ← collect source rest found
    let some ci := source.find? n | throw <| IO.userError s!"Missing input declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    if ci matches .axiomInfo _ then
      throw <| IO.userError s!"Axiom in the requested dependency closure: {n}"
    let extra := match ci with
      | .inductInfo v => v.all ++ v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | .quotInfo _ => [`Eq]
      | _ => []
    return ← collect source (ci.getUsedConstantsAsSet.toList ++ extra ++ rest) (found.insert n ci)

private def checkedAdd (env : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := do
  match env.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok env => return env
  | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)

private def rebuild (source : Kernel.Environment) (roots : List Name) : IO Kernel.Environment := do
  let closure ← collect source roots
  let mut env := (← mkEmptyEnvironment 0).toKernelEnv
  unless env.constants.toList.isEmpty do throw <| IO.userError "Initial kernel contains declarations"
  let mut todo := closure
  if closure.toList.any (fun (_, ci) => ci matches .quotInfo _) then
    -- Lean's quotient type, constructor and eliminators are generated together by
    -- a kernel primitive. Quot.sound is a separate axiom and is never installed.
    let eqDecls ← collect source [`Eq]
    env ← env.replay eqDecls
    env ← checkedAdd env .quotDecl
    for (n, ci) in closure.toList do
      if eqDecls.contains n || (ci matches .quotInfo _) then todo := todo.erase n
  env ← env.replay todo
  for (n, ci) in closure.toList do
    let some out := env.find? n | throw <| IO.userError s!"Replay omitted {n}"
    unless ci.levelParams == out.levelParams && ci.type == out.type &&
        ci.value? (allowOpaque := true) == out.value? (allowOpaque := true) do
      throw <| IO.userError s!"Replay changed the type, universes or body of {n}"
  for (n, ci) in env.constants.toList do
    if ci matches .axiomInfo _ then throw <| IO.userError s!"Axiom in the replayed kernel: {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial replay: {n}"
  for n in forbidden do
    if (env.find? n).isSome then throw <| IO.userError s!"Forbidden constant present: {n}"
  return env

private def negativeControl (source : Kernel.Environment) (n : Name) : IO Unit := do
  let some (.axiomInfo info) := source.find? n
    | throw <| IO.userError s!"Missing negative-control axiom {n}"
  let base ← rebuild source info.type.getUsedConstantsAsSet.toList
  let alias := Declaration.defnDecl {
    name := `MUKernelAudit.probe, levelParams := info.levelParams, type := info.type
    value := .const n (info.levelParams.map Level.param), hints := .opaque, safety := .safe }
  match base.addDeclCore 0 0 alias (cancelTk? := none) with
  | .error (.unknownConstant _ missing) =>
    unless missing == n do throw <| IO.userError s!"Unexpected missing dependency: {missing}"
  | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
  | .ok _ => throw <| IO.userError s!"Kernel accepted a proof using absent {n}"
  -- The positive comparison is isolated from all actual target environments.
  let admitted ← checkedAdd base (.axiomDecl info)
  discard <| checkedAdd admitted alias
  IO.println s!"control {n}: kernel rejects absent constant; alias accepted in isolated admitted copy"

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def audit (modules : List String) (inventoryOnly := false) : IO Unit := do
  initSearchPath (← findSysroot)
  let inputs := modules.toArray.map fun s => ({module := s.toName} : Import)
  let loaded ← importModules inputs {} (trustLevel := 0) (level := .private)
  let source := loaded.toKernelEnv
  let mut targets := #[]
  for (name, ci) in source.constants.toList do
    let some idx := loaded.getModuleIdxFor? name | continue
    let owner := loaded.header.moduleNames[idx.toNat]!
    if modules.contains owner.toString then
      if inventoryOnly then
        IO.println s!"host\t{owner}\t{kind ci}\t{name}"
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Axiom declared in edition module {owner}: {name}"
      if ci.isPartial && name == name.getPrefix.str "_unsafe_rec" then
        let some (.defnInfo original) := source.find? name.getPrefix
          | throw <| IO.userError s!"Orphan partial runtime companion {name}"
        unless original.safety == .safe && loaded.getModuleIdxFor? name.getPrefix == some idx do
          throw <| IO.userError s!"Unverified partial runtime companion {name}"
        IO.println s!"runtime-extra\t{owner}\t{name}\t{name.getPrefix}"
      else
        targets := targets.push (owner.toString, name, ci)
  if inventoryOnly then return
  if targets.isEmpty then throw <| IO.userError "No local declarations found"
  let mut failures := 0
  targets := targets.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1.toString < b.2.1.toString))
  for (owner, n, ci) in targets do
    let checked? ← try pure (some (← rebuild source [n])) catch e => do
      IO.eprintln s!"FAILED\t{owner}\t{n}\t{e}"
      pure none
    let some checked := checked? | failures := failures + 1; continue
    IO.println s!"checked\t{owner}\t{kind ci}\t{n}\t{checked.constants.toList.length}\t0\t0\t0\t{checked.quotInit}"
  if failures > 0 then throw <| IO.userError s!"{failures} local declaration(s) failed kernel replay"
  let combined ← rebuild source (targets.map (·.2.1)).toList
  let outputNames := combined.constants.toList.map Prod.fst
  let outputNames := outputNames.mergeSort fun a b => a.toString ≤ b.toString
  for n in outputNames do
    let ci := (combined.find? n).get!
    let owner := loaded.getModuleIdxFor? n |>.map fun i => loaded.header.moduleNames[i.toNat]!
    IO.println s!"member\t{owner.getD .anonymous}\t{kind ci}\t{n}"
  -- Encode just the checked constants, without importing Init, edition .oleans,
  -- compiler code, syntax registrations or any elaboration-time extensions.
  let cs := outputNames.toArray.map fun n => (combined.find? n).get!
  let image : ModuleData := { isModule := false, imports := #[], constNames := cs.map (·.name),
                               constants := cs, extraConstNames := #[], entries := #[] }
  saveModuleData "ZeroAxiomKernel.olean" `ZeroAxiomKernel image
  IO.println s!"combined\t{cs.size}\t0\t0\t0\t{combined.quotInit}"
  for n in forbidden do negativeControl source n
  IO.println s!"complete\t{targets.size} declarations\t{modules.length} modules"

/-- In a new process, load only the stripped logical olean and recheck all of it. -/
def verifyImage : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData (← findOLean `ZeroAxiomKernel)
  unless data.imports.isEmpty && data.extraConstNames.isEmpty && data.entries.isEmpty &&
      data.constNames == data.constants.map (·.name) do
    throw <| IO.userError "Stripped olean contains imports, extension data, extra names or a malformed index"
  let loaded ← importModules #[{module := `ZeroAxiomKernel}] {} (trustLevel := 0) (level := .private)
  unless loaded.header.moduleNames == #[`ZeroAxiomKernel] do
    throw <| IO.userError s!"Unexpected image imports: {loaded.header.moduleNames}"
  let source := loaded.toKernelEnv
  let names := source.constants.toList.map Prod.fst
  if names.isEmpty || names.length != data.constants.size then
    throw <| IO.userError "Empty module or duplicate names in the stripped olean"
  let checked ← rebuild source names
  unless names.length == checked.constants.toList.length do
    throw <| IO.userError "Kernel image declaration count changed"
  IO.println s!"image-verified\t{names.length}\t0\t0\t0\t{checked.quotInit}"

end MUKernelAudit

def main (modules : List String) : IO Unit := do
  if modules == ["--verify-image"] then return ← MUKernelAudit.verifyImage
  if let "--host-inventory" :: rest := modules then
    return ← MUKernelAudit.audit rest true
  if modules.isEmpty then throw <| IO.userError "Usage: KernelAudit.lean Module [OtherModule ...]"
  MUKernelAudit.audit modules
