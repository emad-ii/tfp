# One foundation, explicit local data: method and empirical quotient

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

**Source**: working MU revision, §§3–6, 19, 25. The theorem numbers below are the IDs used in CLAIMS.md. This note concerns the specified working revision, not the unchanged public PDF. It does not certify the rest of the manuscript.

**What the root says**: MU asserts the existence of a valid inference from consistent grounds. The direct identity certificate needs a consistent premise and validity at that premise, not a prior, selector, operator, or learning law. When later arguments say “for a consequence relation,” “for an answer groupoid,” or “under a law on histories,” these are arguments about the *specified subject*, not implicit components of MU. Theorems about such inputs should not carry an unused MU binder to suggest a stronger entailment.

## Claim map

Lean names without a namespace prefix are in `Foundation.MethodExtensions`.

| ID | Endpoint | Exact scope and qualifications |
|---|---|---|
| 3.1 | `Method.invariant_iff_unique_descent`; `presentation_naturality_iff` | Unique dependent descent on a surjection. Across different descriptions, coherent transport on presentations is equivalent to a unique natural point section agreeing there. Constancy inside fibres alone does not imply naturality. |
| 3.2 | `Method.Problem.unique_full_report`, `candidateQuotientEquiv`; `full_groupoid_report_iff` | Both extensional and groupoid forms: a representation of the candidate labels with **all inherited arrows** is equivalent to the supported answer groupoid iff every object is represented up to isomorphism. This retains higher symmetries of objects, not just their equivalence classes. |
| 3.3 | `naturalPointsEquivFixed`, `moved_point_excluded`; `MURootAudit.exchanged_pair_with_fixed_third` | On each connected groupoid of descriptions, evaluation at a base gives the exact equivalence between natural sections and fixed points. A symmetry moving a point excludes that point, not every other point. A unique fixed point singles out the natural section, not the full supported object family. |
| 3.4 | `complete_reports_from_presentations`, `presentation_naturality_iff`, `MURootAudit.coarsest_faithful_repair`, `MURootAudit.sound_choice_not_a_determination` | Sound and exhaustive reports, chosen independently at each presentation, agree with its full answer and transport across every redescription. A retained distinction or working choice is a component of the specified grounds. |
| 3.5 | `three_readings_descend_iff`, `MURootAudit.warrants_of_refine`, `MURootAudit.invariant_but_unsupported` | Extensional version of all three forms: support, point selector and operation descend together iff their complete outcomes on each fibre agree. Equality of operations is on every argument. Validity of the supplied grounds is not inferred from descent; the earlier warrant lemmas handle truth in all compatible models. No theorem about the external provenance of rules is asserted. |
| 3.6 | `Method.RuleBook.least_closure`, `theory_fullAnswer` | Existing checked proof: least closure and exactly the sentences derivable in the specified language and calculus. |
| 4.1 | `episode_iff` | In the recorded-episode semantics: validity, content and operator execution describe the same transition. Separate witnesses agree because their recorded premises and conclusions do. The three roles are constitutive, not three logically independent predicates; if “none can be removed” means independence, that stronger reading is false. |
| 5.1 | `Root.Consequence.mu_of_reflexive`, `Root.Consequence.weakest_sufficient`, `IdentityCertificate.mu`, `judgement_witnesses_mu` | Direct witness, minimality in the entailment preorder, and subsequent self-application to a represented valid assessment from consistent grounds. No claim that bare existence selects the logic or empirical grounds. Proof order is also visible in the source imports: Existence imports only MU. |
| 6.1 | `impossibility_iff_empty_complete`, `Method.Problem.exists_answer_iff` | Exactly when every candidate fails, the empty report is sound and exhaustive. A revised problem has a nonempty report exactly when a new feasible candidate exists. |
| 19.1 | `IdentityCertificate.mu` | Finite direct proof without any MU premise. Reflexivity and a consistent premise are visible local conditions of the witness argument. |
| 19.2 | `derivable_outside_premises`, `CarrollFormula.goal_requires_rule` | Exact last-rule inversion under the necessary condition that B is not already a stated premise; separately checked for all finite iterations of the licensing proposition with the two distinct atoms A,B. Source adjustment needed for the general reading. |
| 19.3 | `ExactUnderdetermination.finite_record_two_continuations` | Existing checked result; independent of this file. |
| 19.4 | `higher_answer`, `higher_answer_not_singleton` | The answer to the actual induced higher-order Problem comprises exactly the supported dependent pairs modulo the stated cross-case equivalence. Two inequivalent surviving pairs exclude any complete singleton report. |
| 19.5 | `signal_realizes_every_ratio`, `posterior_shift` | Every positive likelihood ratio is attainable at the same signal by genuine binary channel rows. The ratio is above, below or equal to one exactly according to the direction of posterior change for a nondegenerate prior and positive likelihoods. |
| 25.1 | `empirical_odds`, `empirical_quotient_descent`, `ExactUnderdetermination.adaptive_odds_unchanged` | General laws on complete histories indexed by allowed policies, including adaptive policies. Normalised odds cancel on every non-null shared event. The separate finite history-weight theorem checks the explicit randomized policy and prefix products. |
| 25.2 | `empirical_quotient_descent`, `learnable_invariant`, `quotient_does_not_imply_learnable` | **Published converse false; source correction required.** Quotient-factorable iff class-invariant. Almost-surely learnable implies invariant, not conversely. Distinct Bernoulli laws with parameters 1/3 and 2/3 on a single accessible bit are distinguishable as laws but have a shared positive atom, precluding any almost-surely correct decision sequence for their distinct labels. |
| 25.3 | `iterated_update_preserves_zero` | Zero prior point mass stays zero after every ordinary finite update. A point outside the model space and a zero-mass point in the topological support of a continuous prior must not be conflated. |

## Source changes flagged for integration

- §6.1: “A constructive answer **may** become available…”; a revision can still have no feasible candidate.
- §19.2: “Unless B is already among the stated premises, a derivation of B must apply a rule.” For the literal regress take distinct atomic A,B.
- §25.2: replace sufficiency for empirical decision by sufficiency for quotient factorisation. The theorem gives a necessary condition on learnability and the exact boundary of invariant information, not a universal learning algorithm.
- §25.3: positive *posterior point mass* needs a positively weighted alternative and positive likelihood. Neighbourhood support is different.

## Reproduce

From `lean/`: `lake env lean -DwarningAsError=true Foundation/MethodExtensions.lean`. All 21 displayed endpoint audits pass. Kernel output contains only `propext`, `Classical.choice`, `Quot.sound` or no axioms. In particular the two witness proofs and general last-rule inversion use **no axioms**. No custom axiom, admitted proof or placeholder was introduced. This is a module check; Foundation integration/build is coordinated separately.
