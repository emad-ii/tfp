# Projection chapters: claim-to-proof map

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

Strict Lean 4.34.1 replay: `cd lean && lake env lean -DwarningAsError=true Foundation/ProjectionExtensions.lean`, exit 0. All 23 paper-facing endpoints print only standard kernel dependencies; no placeholders, custom axioms or unsafe declarations. All endpoint names belong to `Foundation.ProjectionExtensions` unless otherwise indicated. Only this module and the present progress file were added.

| Claim | Status | Exact scope and evidence |
|---|---|---|
| 11.4 | Checked on explicit finite scope; broader analytic wording not checked | `interior_tilt_on_support` proves the necessary exponential form for finitely many attained moment equalities and a finite alphabet, with interiority only on the actual (possibly proper) reference support. It needs no orthogonality or independence of features, unique multipliers, or normalized reference. As written the text says “interior” without specifying a topology or admissible directions and invites an arbitrary measure-space reading; mark finite scope in the theorem, or state and prove the extra analytic hypotheses separately. |
| 11.5 | Checked, all four regimes and exact boundaries | The minimum is attained by `complexity_minimum`; `complexity_extremes` handles infeasibility, the minimum and the uniform regime; `complexity_boundary` explicitly proves the uniform law on *all* tied minimum atoms; `no_finite_gibbs_at_boundary` characterizes the nonconstant obstruction. `gibbs_mean_strictAnti` proves strict monotonicity from the symmetric-KL identity (no variance calculus); `gibbs_mean_limit` proves convergence to the minimum after exact centering; `complexity_interior` proves existence and uniqueness of a positive multiplier and of its optimizer. For a family of specified representations these statements quantify case by case, without selecting one complexity coordinate. |
| 12.1 | Checked for the stated comparison, with a precise infimum convention | `all_attainments` identifies the full minimizer set with the feasible level set at any existing infimum, even when empty; existing `EpistemologyAudit.individually_not_jointly_preservable` is the exact three-atom witness. General real departure on a nonempty feasible set needs a bound, or an extended-real infimum, before asking for a numerical certificate. No theorem infers the minimum-departure objective from the bare existential MU. |
| 12.2 | Checked for the finite-divergence case; distinguish infeasibility | `accounting_retention` derives the full supported update from the actual finite Accounting hypotheses (positive scale preserves the whole argmin); `finite_retention_certificate` gives the greatest lower bound and exact attainment set for every nonempty supported face, with no closedness requirement. Existence/uniqueness on closed convex constraints is `Information.existsUnique_kl_projection`. Credal priors apply this case by case. `all_infinite_is_not_finite` proves that if no finite-divergence candidate exists, every extended KL score is infinite and a literal argmin misleadingly returns every feasible law. Report this separately as “no finite-divergence update.” This is not an ordinary finite tie. |
| 12.3 | Checked, four clauses | (i) Same inputs give the same full minimizer set, not necessarily a unique point. (ii) `relabel_retention` transports the whole posterior correspondence, including infinite costs, under an alphabet bijection. (iii) `product_cost_split` derives the mutual-information gap; `factorwise_full_answer` identifies *all* joint optimizers as products of factorwise optimizers with factorwise constraints and attained finite optima, without assuming product candidates. (iv) `joint_optimizers_exact` pins down the marginal and every active conditional's minimum cost; `free_branch_keeps_prior` shows zero cost fixes the untouched row; `marginal_preserved_iff_constant` proves exactly when the free marginal stays unchanged. The paper’s four-atom numbers are in `Foundation.ConditionalCost`. |
| 12.9 | Checked for moment equalities and the stated alternation domain | `joint_order` and `simultaneous_moment_projection` prove order independence and uniqueness from one finite-divergence common point; prior support need not be full. `supported_pythagorean` restricts to the actual support and proves exact KL equality; `one_pass_on_support` proves the retained-first-family clause on that same weak scope; `commuting_one_pass_on_support` proves the commuting clause. Existing `Information.alternating_moment_projections_either_order` covers the separate stronger positive-reference/common-positive-witness hypotheses of Corollary 12.8. Write “finite affine moment families” if “finite linear constraints” might be read to include halfspaces. The one-pass proof here does not assert that inequalities, arbitrary convex sets, or nonlinear sets behave as affine equality families. |

Working-TeX recommendations (no TeX edited in this lane):

- §11.4: “On a finite alphabet with a fixed reference measure and finitely many attained moment equalities, a relative-interior MaxEnt solution on the reference face has [the exponential form].” “Relative-interior” here is made exact as positive on every coordinate of the reference support. Strict convergence of multipliers, or the existence of a nontrivial solution on an arbitrary measure space, is not claimed.
- §12.1: “Report the entire minimiser set and the unattained infimum when it exists in the stated cost scale.”
- §12.2: “When no feasible law has finite divergence from the current state, there is no finite-divergence update.” This differentiates an uninformative formal argmin at infinity from a tied finite posterior.
- §12.9: use “finite affine moment families” for the one-pass claim; preserve the separate Corollary 12.8 positivity conditions for alternating convergence.

## Fresh source and dependency audit

Source SHA-256: `3947f9bb919af9bd1cb266b9e2a281370ef557322c5887247c7a1581f73b3ae0`

```text
'Foundation.ProjectionExtensions.interior_tilt_on_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.complexity_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.complexity_extremes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.complexity_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.no_finite_gibbs_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.gibbs_mean_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.gibbs_mean_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.complexity_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.all_attainments' depends on axioms: [propext, Quot.sound]
'Foundation.ProjectionExtensions.finite_retention_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Foundation.ProjectionExtensions.accounting_retention' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.all_infinite_is_not_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.relabel_retention' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.product_cost_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.factorwise_full_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.joint_optimizers_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.free_branch_keeps_prior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.marginal_preserved_iff_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Foundation.ProjectionExtensions.joint_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.simultaneous_moment_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Foundation.ProjectionExtensions.supported_pythagorean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.one_pass_on_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.ProjectionExtensions.commuting_one_pass_on_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
