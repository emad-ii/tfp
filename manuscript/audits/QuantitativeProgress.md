# §8.1: substantive quantitative cascade

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

`Foundation/QuantitativeCascade.lean` passes `lake env lean -DwarningAsError=true Foundation/QuantitativeCascade.lean`. All eight public theorem audits report only propext, Classical.choice, Quot.sound; no placeholders or custom axioms.

## One shared finite problem

`quantitative_cascade` takes an explicit calibrated Boolean event readout on finite atoms, a specified exact information-accounting rule, an indexed family of normalized reference cases, and stated feasible sets. It uses those inputs together rather than taking the four conclusions as premise propositions.

1. **Probability.** The current probability weights are read from the singleton events, not supplied independently. `atoms_law`, `event_from_atoms` and `atoms_unique` prove normalisation, recovery of all Boolean event values, and uniqueness. The endpoint gives the uniquely normalized additive coordinate and the ordered product rule on positive events.
2. **Information.** `accounting_determines_kl` identifies one positive factor for every supported normalized law comparison. The endpoint also exposes the weighted marginal/conditional decomposition when the original marginal is the *actual current law read from the Boolean events*. The extra accounting requirement is named and is not inferred from a bare existence witness.
3. **Starting belief.** The entire indexed family of finite attained initial optima for the characterized cost equals the corresponding KL family, not just one chosen minimizer. The uniform counting case is the whole Shannon-entropy maximizer set.
4. **Revision.** The exact same cost ranks finite revisions of the actual current law subject to the intersection of retained and new constraints. Separately `answerPaths` compares *every* initial completion followed by its exact revision, using the first-stage output itself as the second-stage reference. `paths_kl` proves that this entire composed relation equals the KL relation; no intermediate prior is an extra premise.

`retention_shapes` preserves the supported domain and the lower-bound certificate, separating no compatible laws, no finite-cost laws, and a real but unattained optimum. When solutions exist, the endpoint retains the entire minimizer set. The finite-law scope is normalized reference **probabilities**; the separate reference-family modules treat scale classes and continuously indexed measure settings. The cascade makes no assertion that a valid inference exists only for Boolean scalars or that the existential MU witness supplies a measurement, a KL accounting requirement, an objective, a reference, or constraints by itself.
