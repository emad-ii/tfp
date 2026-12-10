import Foundation
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Replay this entry point after building Foundation. The kernel transitive
dependency check covers theorems, definitions and opaque declarations in local Foundation modules,
including private lemmas and declarations outside the Foundation namespace.
Any project axiom, placeholder, or nonstandard imported axiom fails. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut definitions : Nat := 0
  let mut allowedUsed : Array Name := #[]
  let modules := env.header.moduleNames
  for (n, idx) in env.const2ModIdx.toList do
    let moduleName := modules[idx]!
    if !(`Foundation).isPrefixOf moduleName then continue
    let some info := env.find? n | continue -- native code stubs have no kernel declaration
    if info.isAxiom then throwError "project axiom: {n}"
    match info with
    | .thmInfo _ => checked := checked + 1
    | .defnInfo _ | .opaqueInfo _ => definitions := definitions + 1
    | _ => continue
    let axioms ← Lean.collectAxioms n
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "nonstandard axiom {a} in {n}"
      unless allowedUsed.contains a do allowedUsed := allowedUsed.push a
  unless checked > 0 do throwError "no local theorems audited"
  logInfo m!"PASS: {checked} local theorem declarations and {definitions} definitions or opaque declarations; transitive axioms: {allowedUsed}."
