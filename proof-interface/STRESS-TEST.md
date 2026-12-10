# What the cascade needs

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../docs/VERIFY.md).

## The main change

The published quantitative cascade takes a ProductReadout. Its meet field already states multiplication on the product scale. The original library derives that scale upstream in the Boolean cascade, where it constructs the readout locally. Both proofs are valid. The join was not exposed in the headline entry point.

The new ambient partition cascade makes that join checked. Its inputs are the raw ambient Boolean readout, jointly realised disjoint-refinement data, a partition, the same marked context, explicit accounting and feasible sets. It first obtains the operational laws from the raw data. Strictness, association and multiplication are not independent hypotheses here. The normalized additive coordinate is unique on the original joins, and the finite readout is obtained by restriction. The atom law is unique for the retained event readings and supplies the actual revision prior. The KL scale is common across the displayed law pairs; for the same accounting operation it is pinned by a nontrivial binary test. The complete optimum sets are compared.

## Negative controls

| Remove or obscure | What fails |
| --- | --- |
| A consistent premise or the reflexive step | The root file has a countermodel in each direction. A witnessed instance of MU alone does not fix the inference relation or a unique answer. |
| Joint richness on the ambient domain | Separate density of coordinate projections is insufficient. The Boolean cascade has a rival. A finite realized image cannot be dense in the unit interval. A finite partition of a rich domain does not have to realize that calibration independently. |
| Disjoint addition or its unit | Squaring preserves products but fails the half-plus-half test. Scaling an additive map by two preserves addition but changes its value at the unit. Both controls are checked in Lean. |
| Exact weighted accounting | The accounting structure contains the weighted chain rule as an explicit condition. It is reused, not derived from MU or from probability. Squared loss provides a concrete two-branch failure of the chain rule. The existing deletion controls also show why the zero-self and strict-positivity conditions matter. |
| Attained finite feasibility | An all-infinite objective has no finite optimum. A complete report may be empty or have many answers; neither is turned into a unique point. |
| Standard vocabulary at the reader interface | Injecting an ordinary definition, a theorem with hidden project vocabulary, or a proof placeholder is rejected. Each mutation runs in a temporary build. |

These examples refute specific weakened statements. They do not show that every possible reformulation needs exactly the same premises. The mathematical claims are checked under their stated conditions; philosophical arguments are read and assessed as arguments.


## Two review passes

**First Principle.** Starting from the raw readout, follow the same context through the ambient calibration, finite restriction, atom law and revision. Going backward, the singleton reads pin the prior. A candidate normalized coordinate is tested against the original disjoint joins, not only against multiplication after regraduation. The binary comparison fixes the information coefficient for the same supplied accounting operation.

**Controlled Discovery.** Work from the strongest proposed result and try removing one condition at a time. The relaxed rivals above show why mere product preservation, mere additivity, or finite projected richness does not determine the raw scale; squared loss separates the accounting branch. The finite-support and finite-attainment controls are independent of the presentation. This is a local negative-control pass, not a claim of an independent human review or second proof kernel.
