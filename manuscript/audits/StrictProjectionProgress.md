# §11.3: strict uniqueness of an attained measure-space KL optimum

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

**Strict local replay:** `cd lean && lake env lean -DwarningAsError=true Foundation/StrictProjection.lean`, Lean 4.34.1, exit 0. Only this module and this report were added. No placeholder, custom axiom, or unsafe declaration.

| Lean endpoint, under `Foundation.StrictProjection` | What it proves |
|---|---|
| `strict_midpoint` | For distinct probability laws absolutely continuous with respect to an arbitrary sigma-finite reference and with integrable log densities relative to themselves, their probability midpoint remains absolutely continuous, has finite log-density cost, and its integrated log-density cost is strictly below the mean of the original costs. Densities may vanish. |
| `unique_attained_minimizer` | Two attained, finite-cost probability minimizers on a midpoint-closed feasible family coincide. A convex feasible family satisfies that closure. Applies to the integrated log-density objective for sigma-finite references, even with infinite total reference mass. |
| `unique_attained_kl_minimizer` | The same exact uniqueness result for generalized KL with an arbitrary finite reference; no normalization of that reference is assumed. |

**Proof.** Radon–Nikodym derivatives of the two laws average at their midpoint. For `φ(x) = x log x`, the Jensen defect is nonnegative and strictly positive when the two actual densities differ. The lower bound on the midpoint value, from monotonicity of log applied to each half-density, bounds the defect above by `log 2` times the average density. That dominates the defect by an integrable nonnegative function even if the reference has infinite mass. Hence the midpoint has finite cost, and a zero integral defect forces equality of densities almost everywhere and therefore equality of measures. This avoids invoking a finite reference to integrate a constant.

**Manuscript scope.** “For a fixed reference and a convex feasible family of probability laws, an attained finite-cost relative-entropy minimizer is unique.” For sigma-finite references interpret relative entropy here as the integrated log-density objective; the normalized finite-reference KL agrees, and generalized finite-measure KL differs by a constant independent of the probability law. This proves uniqueness, not attainment. The finite counting identity is a separate clause. Never omit finite cost: a completely unsupported convex family can otherwise “minimize” at infinity at every feasible law.

## Source and kernel audit

Source SHA-256: `7727e0875cbeec44bd407fa6cc603ed722373703dfe65241998d0c8378f11552`

```text
'Foundation.StrictProjection.strict_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.StrictProjection.unique_attained_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.StrictProjection.unique_attained_kl_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
```
