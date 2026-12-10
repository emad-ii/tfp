# §11.4: exponential families on general measure spaces

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

The mathematically substantive extension is checked, not a finite reduction and not a stationary-multiplier premise. Strict Lean 4.34.1 replay: `cd lean && lake env lean -DwarningAsError=true Foundation/GeneralProjection.lean`, exit 0. All five audited declarations depend only on standard Lean axioms. This lane added only `lean/Foundation/GeneralProjection.lean` and this report.

## Exact endpoint

`Foundation.GeneralProjection.exponential_family_of_kl_minimum`:
- arbitrary measurable state space;
- finite, not necessarily normalized, reference measure `μ`;
- a finite list of specified expectation constraints;
- an attained optimizing probability law `P`, absolutely continuous with respect to `μ`, with finite KL and integrable feature functions;
- “interior” means precisely a density positive `μ`-almost everywhere, expressed by `μ ≪ P`.

It returns real coefficients and a finite, strictly positive `Z`, establishes integrability and the identity of `Z` with the partition integral, and proves the RN density is exactly the claimed exponential family `μ`-almost everywhere. There is no hypothesis of bounded feature functions, a finite alphabet, linear independence of features, existence of multipliers, a stationary equation, or differentiability of a map on a space of measures. Coefficients may be nonunique when the observables are dependent.

`Foundation.GeneralProjection.exponential_family` proves the same result for a sigma-finite (possibly infinite) reference using the integrated log-density objective. For finite-reference comparisons this objective differs from generalized KL by a constant independent of the feasible probability law. When the reference is an infinite measure, the usual generalized finite-measure KL should not be written as if a reference-mass correction were finite; say “integrated log-density objective” explicitly.

## Proof shape

1. For any bounded measurable test whose pairing with the constant and every feature is zero, `P.withDensity (1 + t h)` is an actual distinct admissible variation for sufficiently small signed `t`, or the original law if the variation is zero. The proof establishes mass normalization, positivity, every moment equality, and finite cost.
2. The pointwise inequality `log d ≤ d − 1` bounds the cost change of that signed variation by `t E[h log(dP/dμ)] + t² E[h²]`. Minimality makes the scalar quadratic have a local minimum at zero; its linear coefficient is zero. No differentiation under an integral.
3. A linear functional vanishing on the common kernel of finitely many linear functionals lies in their span. Indicator tests turn that identity on bounded tests into equality of the log density and the affine feature combination almost everywhere. Normalization gives the displayed partition formula.

## Suggested manuscript wording

“Let the reference be a finite measure and let the feasible probability laws satisfy finitely many integrable expectation constraints. An attained MaxEnt minimiser of finite divergence whose density is positive almost everywhere relative to the reference has the displayed exponential density.” The sigma-finite extension can be included with the indicated objective, if useful. The paper may keep the word “interior” if it defines this meaning; a topological interior of an infinite-dimensional simplex is not used.

## Source and kernel audit

Source SHA-256: `60e3c42f25a3db305ad94b22d667b88eb73c49b378e62b46306f5b72a8f1d2b2`

```text
'Foundation.GeneralProjection.bounded_stationarity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.GeneralProjection.bounded_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.GeneralProjection.log_density_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.GeneralProjection.exponential_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.GeneralProjection.exponential_family_of_kl_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
