import Foundation
import Lean.Util.CollectAxioms

/-! Replay this entry point after building Foundation. The kernel transitive
dependency check covers every theorem in a local Foundation module,
including private lemmas and declarations outside the Foundation namespace.
Any project axiom, placeholder, or nonstandard imported axiom fails. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut allowedUsed : Array Name := #[]
  for (n, idx) in env.const2ModIdx.toList do
    let moduleName := env.header.moduleNames[idx]!
    if !(`Foundation).isPrefixOf moduleName then continue
    let some info := env.find? n | continue -- native code stubs have no kernel declaration
    if info.isAxiom then throwError "project axiom: {n}"
    if !info.isTheorem then continue
    let axioms ← Lean.collectAxioms n
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "nonstandard axiom {a} in {n}"
      unless allowedUsed.contains a do allowedUsed := allowedUsed.push a
    checked := checked + 1
  unless checked > 0 do throwError "no local theorems audited"
  logInfo m!"PASS: {checked} local theorem declarations; transitive axioms: {allowedUsed}."
