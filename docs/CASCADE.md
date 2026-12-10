# The determination cascade

The paper starts from the possibility of consistent inference. Given a question and a set of grounds, the complete-answer method reports every compatible answer. The later sections apply that method to probability, relative entropy, and belief revision.

[Paper](../manuscript/Intelligent%20Epistemology.pdf) · [Numbered claim map](../manuscript/CLAIMS.md) · [Verify in Lean](VERIFY.md)

| Step | What enters here | What follows | Lean |
| :-- | :-- | :-- | :-- |
| **Witness MU** (§2) | A represented valid inference from consistent grounds; a reflexive singleton gives a witness. | There is an instance of consistent inference. The witness does not have to supply a whole inferential practice. | [`mu_of_reflexive`](../manuscript/lean/Foundation/Existence.lean#L34) |
| **Determine the method** (§3) | A specified question, grounds, and what counts as the same answer. | Soundness and exhaustiveness determine one complete report. Equivalent descriptions carry that report to each other. One report can contain many answers, or none. | [`unique_full_report`](../manuscript/lean/Foundation/Method.lean#L69) · [`invariant_iff_unique_descent`](../manuscript/lean/Foundation/Method.lean#L147) · [`presentation_naturality_iff`](../manuscript/lean/Foundation/MethodExtensions.lean#L27) |
| **Determine probability** (§9) | Compatible Boolean readouts and the stated realization and refinement rules. | A unique calibrated additive coordinate, with the probability product law on positive conditioning events. The atom law gives the probability of each event. | [`operational_from_disjoint`](../manuscript/lean/Foundation/OperationalLifting.lean#L291) · [`conditional_probability`](../manuscript/lean/Foundation/BooleanCascade.lean#L215) |
| **Determine relative entropy** (§10) | Exact accounting for joint and conditional changes of law, with the stated branch weighting and regularity. | On supported finite laws, the cost is KL divergence times a single positive scale. | [`accounting_determines_kl`](../manuscript/lean/Foundation/InformationCharacterization.lean#L386) |
| **Determine completion and revision** (§§11–12) | Eligible references and feasible sets for the stated minimum-departure questions. | KL gives the full set of optima. At a counting reference, completion is MaxEnt. For revision, the current law comes from the Boolean readout and the feasible set keeps both retained and fresh constraints. | [`finite_opt_kl`](../manuscript/lean/Foundation/QuantitativeCascade.lean#L60) · [`counting_opt`](../manuscript/lean/Foundation/QuantitativeCascade.lean#L83) · [`paths_kl`](../manuscript/lean/Foundation/QuantitativeCascade.lean#L154) |

## How probability enters the revision rule

The [Lean statement](../manuscript/lean/Foundation/QuantitativeCascade.lean#L186) sets the reference for revision to the probability law obtained from the current Boolean readout. The same positive multiplier of KL divergence applies to every supported pair, so it preserves the ordering of candidates in both minimizations. The result covers the sets of optima, including ties and cases with no finite attained optimum.

The table lists the conditions used at each step. The possibility of consistent inference is the starting point; the quantitative results use the Boolean, accounting and reference conditions listed alongside them.

[Try the coin example](../notebooks/read-intelligent-epistemology.ipynb) to see how an observation can fix a prediction while leaving several mechanisms possible.
