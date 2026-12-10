import Statements
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Fail on a project-local symbol in a public type, on a new definition
in this interface module, or on any nonstandard transitive axiom. -/

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut statements : Array Name := #[]
  for (name, idx) in env.const2ModIdx.toList do
    let moduleName := modules[idx]!
    if moduleName != `Statements then continue
    let some info := env.find? name | continue
    unless info.isTheorem do throwError "non-theorem declaration in Statements: {name}"
    for dependency in info.type.getUsedConstants do
      if let some i := env.const2ModIdx[dependency]? then
        let owner := modules[i]!
        if (`Foundation).isPrefixOf owner || owner == `Statements then
          throwError "project-local constant {dependency} in the type of {name}"
    let axioms ← Lean.collectAxioms name
    for a in axioms do
      unless allowed.contains a do throwError "nonstandard axiom {a} in {name}"
    statements := statements.push name
    logInfo m!"{name} | {axioms}"
  unless statements.size == 7 do throwError "expected seven statements, found {statements.size}"
  logInfo "PASS: seven reader statements; zero local constants in their types; no new definitions."
