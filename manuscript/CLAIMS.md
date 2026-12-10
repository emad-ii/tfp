# Paper-to-Lean map

The ten Results in the [canonical paper](Intelligent%20Epistemology.pdf) are the claims checked by this Lean release. The Discussions and examples supply the argument and its context.

| Result | Checked declarations | Scope |
| --- | --- | --- |
| 1. Consistent inference | [Foundation.Root.Consequence.mu_of_reflexive](../proof/Foundation/Existence.lean), [Foundation.Root.Consequence.no_sound_denial](../proof/Foundation/Existence.lean), [Foundation.Root.denial_consistency_countermodel](../proof/Foundation/Existence.lean) | Reflexivity and a consistent premise. Sound denial and syntactic consistency are distinct. |
| 2. Determination as a graph | [Foundation.RelationalMethod.invariant_iff_graph_single_valued](../proof/Edition/RelationalMethod.lean), [Foundation.RelationalMethod.graph_unique_everywhere](../proof/Edition/RelationalMethod.lean), [Edition.Groupoid.splitDescent](../proof/Edition/Groupoid.lean), [Edition.Groupoid.globalFactorExists_iff](../proof/Edition/Groupoid.lean) | Graph uniqueness; global realization without a supplied section is equivalent to relational unique choice. |
| 3. Complete answers | [Foundation.RelationalMethod.full_report_unique_pointwise](../proof/Edition/RelationalMethod.lean), [Foundation.RelationalMethod.one_answer_class_iff](../proof/Edition/RelationalMethod.lean) | Report saturation and exact single-class criterion for the given equivalence. |
| 4. Finite probability readings | [Edition.Cascade.reconstruct](../proof/Edition/Cascade.lean), [Edition.Cascade.conditional_product](../proof/Edition/Cascade.lean), [Edition.Cascade.calibrated_event](../proof/Edition/Cascade.lean) | Additive finite counts, positive normalization and the calibrated event coordinate. |
| 5. Scope of KL uniqueness | [Edition.ScopedKL.native_kl_formula](../proof/Edition/ScopedKL.lean), [Edition.ScopedKL.unique_up_to_scale](../proof/Edition/ScopedKL.lean) | Supported finite cost, calibrated logarithmic carrier, exact accounting and positive global point scale. |
| 6. A joint record determines its channel | [Edition.MeasuredJointLaw.joint_recovers](../proof/Edition/MeasuredJointLaw.lean), [Edition.MeasuredJointLaw.joint_same](../proof/Edition/MeasuredJointLaw.lean) | The same positive-total joint table up to a common scale. Zero-marginal rows do not affect the reconstruction. |
| 7. The marked observation | [Edition.MarkedSignalDetermination.reached_iff_bayes](../proof/Edition/MarkedSignalDetermination.lean), [Edition.MarkedSignalDetermination.realized_iff_optimal](../proof/Edition/MarkedSignalDetermination.lean), [Edition.MarkedSignalDetermination.counting_maxent](../proof/Edition/MarkedSignalDetermination.lean) | Reached readings, Bayes and native KL select one law. Counting MaxEnt requires a uniform reference. |
| 8. What the update costs | [Edition.HistoryKLDetermination.cell_log_determination](../proof/Edition/HistoryKLDetermination.lean) | Exact signed rational cuts of the cell sum and event surprise characterize the reached chart on the live face. |
| 9. One finite learning determination | [MarkedLearningFull.cascade_ends_in_finite_learning](../proof/Edition/FiniteRecords/MarkedLearningFull.lean) | One statement shares the joint record, KL optimum and Bayes posterior with every finite window. The paper normalizes the exact count inequality. |
| 10. Finite posterior averaging | [PosteriorComposition.posterior_tower](../proof/Edition/PosteriorComposition.lean) | A normalized finite test and positive terminal mass. Conditional averaging agrees with the composite posterior. |


## Supplement: softmax before KL

The finite bit version in “Softmax before relative entropy” is checked by
[Edition.OddsSoftmax](../proof/Edition/OddsSoftmax.lean). The checked
claims are cancellation of the three observed relative odds, determination
of the powers of two from live triples and the bit calibration, normalized
recovery from a common reference reading, and an exact binary counterexample.
Pair locality and the availability of those comparisons are conditions of
the result. The monotone extension to all real marks is argued in the text;
it is not an additional kernel claim. The module imports finite natural
arithmetic, with no cost, entropy or KL input.

## Supplement: the cost of a paired mark

[Edition.MarkedTypeReading](../proof/Edition/MarkedTypeReading.lean) reads
one nonempty set of marked words under two finite rational product laws.
All words have the retained counts. The common multiplicity cancels, and
the resulting ratio is the exponentiated code used by the existing KL
evaluator. At fixed revised counts, equality of scores is equivalent to
equality of the before-probability of this mark, without recovering the whole
before-law. See the paper's remark “The same record, read against two laws.”
The finite supported case is checked; the logarithmic interpretation and the
off-support convention are explained in the paper.
