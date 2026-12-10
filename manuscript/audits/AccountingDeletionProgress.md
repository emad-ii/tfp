# Exact deletion tests for the finite accounting interface

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

`Foundation.AccountingDeletion.offsetWithoutSelf` constructs the typed score `KL(q,p) + log(card α)` with strict positivity off the diagonal, factor-swap, and exact final-weighted chain accounting; `removing_self_allows_nonzero_baseline` gives its positive unchanged cost on the Boolean uniform law. Distinct normalized laws force at least two atoms. Logarithmic product cardinality is additive, and the normalized final marginal makes the row offset contribute exactly once. No empty alphabet is assumed possible for a law.

`zeroWithoutPositive` constructs the typed zero score with unchanged-state zero, factor-swap and exact final-weighted chain; `removing_positivity_allows_zero_change` exhibits the supported off-diagonal Boolean point-to-uniform transition of zero cost. These are exact single-field deletion witnesses in the stated finite interface, not a claim that the other fields are all independent.

`cd lean && lake env lean -DwarningAsError=true Foundation/AccountingDeletion.lean` passed. All four endpoints depend only on `propext, Classical.choice, Quot.sound`. No placeholders, new axioms, or other edits.

Source SHA-256: `ed6969f90d586bbaed0ee30980d4a500b0c5515e4e02f7c3f9ff3425f65ec092`.
