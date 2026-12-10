# The scoped KL theorem (§10.5), without additional kernel axioms

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

On a shared calibrated scalar carrier, fix the marked logarithmic
coordinate. An admissible cost obeys exact final-state branch accounting
and is faithful on supported finite laws. `Edition.ScopedKL.unique_up_to_scale`
proves that the ratio between any two admissible costs is their ratio
on the same nontrivial point experiment. The comparison is written
as cross multiplication, so its statement does not require a quotient
type or division of costs. `Edition.ScopedKL.native_kl_formula` proves
the weighted logarithmic sum on a correctly marked support, with zero
final-mass branches contributing zero.

The carrier supplies its ordinary algebra, order and a positive log
coordinate: the negative logarithm inverts the decay map, which turns
addition into multiplication. These are explicit hypotheses about the
carrier, not axioms added to Lean. The logarithm is never evaluated at
zero. The proof does not infer exact branch accounting from probability.
The separate ordinary-real realization and the wider paper use the
standard Lean library axioms, as recorded in the main verification note.

Run `bash replay.sh` with Lean 4.34.1. The script rebuilds the sources
without Mathlib, replays the endpoint dependency closure in an empty
kernel, and reloads the stripped image in a separate process.
