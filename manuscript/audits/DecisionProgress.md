# Decision chapters: claim-to-proof map

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

Fresh local, strict replay: `cd lean && lake env lean -DwarningAsError=true Foundation/DecisionExtensions.lean`, Lean 4.34.1, exit 0. Source SHA-256: `e6bf630a5bd132262f7b42862018914e3eb32363ba2ac1a0d3a4722eaa6481e3`. The 25 public endpoints print kernel dependencies; all are subsets of `propext, Classical.choice, Quot.sound`. No placeholder, project axiom or unsafe declaration. The module is independently importable. All declarations below are in `Foundation.DecisionExtensions`. The parent workspace controls the aggregate import, working TeX and overall ledger.

| Source | Status | Exact scope and Lean endpoint |
|---|---|---|
| 13.1 | Checked | `plural_report` proves exact reporting for plural alternatives and rules out every singleton; `selected_report` computes what supplying a compatible selector does. The starting point is the definition of a sound and exhaustive report, not that the abstract existential MU chooses a point. |
| 13.2 | Checked | `report_ext` proves equality of full reports under mutual transport of all realised cases, without requiring identical presentations. `same_belief_different_actions` exhibits different strict optimal choices with the belief fixed, on any probability space. Definitional identity of problems is distinct from necessary inequality of answers. |
| 13.3 | **Checked on corrected statement only** | `resolute_face` equates all extended-cost minimisers with all real-KL minimisers on the supported face. `resolute_finite_reference` derives exactly one minimiser for every finite nonnegative reference on a closed convex feasible family of laws with a finite-divergence member; this is not limited to normalized or full-support references. `resolute_reference_can_tie` disproves the final unqualified sentence of the source: two distinct binary laws genuinely tie for a single normalized reference on a nonconvex family. Correct the sentence: a numerical report is determined when the retained minimiser is unique or a selector picks one. |
| 14.1 | Checked | `choice_identity`, `choice_attained`, `choice_optimal`: exact finite-KL integral identity for general probability measures, proof that the tilt belongs to the integrable/finite-KL domain, sharp upper bound with equality iff measures coincide. Uses integrability of the exponential and the absolute tilted first moment, not a finite approximation. |
| 14.2 | Checked | `choice_support`: both absolute-continuity directions for a finite-valued tilt and absolute continuity after restriction; `restricted_choice_density`: exact normalized indicator-weight formula for a hard exclusion. A probability law on a restricted set requires positive allowed mass. |
| 14.3 | Checked (input semantics) | Typed arguments of `choice_identity` separate reference, utility and cost; `choice_change_of_units` shows precisely that changing the specified inputs need not change the decision distribution. The distinct roles are definitions in this theorem, not a selection of a numerical utility or cost by MU. |
| 14.4 | **Checked on precise dominance wording** | `dominates_iff`, `undominated_above`, `unique_undominated`: a finite nonempty menu has maximal actions; each dominated action has an undominated dominator, and a singleton maximum strictly dominates every other action. Valid for an arbitrary, possibly infinite, credal family. The phrase “worse ... under every probability state” must say weakly worse under every state and strictly worse under at least one. Identical payoffs on some states do not refute dominance. |
| 14.5 | Checked | `warm_limit` gives normalized-reference convergence; `support_top` obtains a maximum on positive support; `cold_limit` proves coordinatewise convergence of the actual normalized tilt to reference-weighted ties. No unique maximizer or full support is assumed. |
| 14.6 | Checked | `score_density_version` identifies the density of the actual tilted measure against the chosen volume, up to a.e. equality. `score` differentiates its smooth representative on an arbitrary charted manifold, then applies the linear raising-of-index map at the point (in particular the chosen inverse metric). An arbitrary a.e. representative is not differentiated. |
| 30.1 | Checked | `same_belief_different_actions`: for every fixed probability law, there are two utility functions with opposite strict optima for a binary menu. This is an existence claim (“may differ”), not a claim that all utility changes alter action. |
| 31.1 | Partial: extensional mathematics checked | `constitutive_criteria` combines unique descent of an operation to its explicit grounds with equality of a complete report to the supported family. `Method.Problem.Redescription.transport_fullAnswer` supplies transport for actual redescriptions. The philosophical judgement that anything *presented as* inference is thereby answerable to these norms is a constitutive reading, not a theorem that utterance forces validity. Report precisely which reading is under audit. |
| 32.1 | Checked | `signal_value`: general underlying probability space, arbitrary signal sub-σ-algebra and finite nonempty action menu; derives integrability of the pointwise conditional maximum, proves comparison of the *actual* maxima via the conditional-expectation identity. No argmax choices are premises. |
| 32.2 | Checked | `inquiry_price` proves all three strict, tied and rejected net-utility comparisons. Supplies no moral preference or cost from MU. |

## Fresh dependency output

```text
'Foundation.DecisionExtensions.plural_report' depends on axioms: [propext, Quot.sound]
'Foundation.DecisionExtensions.selected_report' depends on axioms: [propext, Quot.sound]
'Foundation.DecisionExtensions.report_ext' depends on axioms: [propext, Quot.sound]
'Foundation.DecisionExtensions.resolute_face' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.resolute_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.resolute_finite_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.resolute_reference_can_tie' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.choice_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.choice_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.choice_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.choice_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.restricted_choice_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.choice_change_of_units' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.dominates_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.undominated_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.unique_undominated' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.warm_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.support_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.cold_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.score_density_version' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.score' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.same_belief_different_actions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.constitutive_criteria' depends on axioms: [propext, Quot.sound]
'Foundation.DecisionExtensions.signal_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'Foundation.DecisionExtensions.inquiry_price' depends on axioms: [propext, Classical.choice, Quot.sound]
```
