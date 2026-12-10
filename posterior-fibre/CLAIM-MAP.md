# Intelligent Epistemology: observational fibres

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../docs/VERIFY.md).

## Which version?

The November 29 baseline names §9.5 “Multiplicative representation of conjunction” and §17.2 “Posterior Convergence”, but lists them as partial and open. Those are not the statuses in the November 30 **MU Working Revision** of the Alternation package. Its final map verifies the 87 headings (kind, number, title and order) against both the paper and the rendered PDF. It contains 212 references to 191 distinct paper-facing declarations in 59 reachable Foundation modules. The separate audit examined 1,154 project theorems; its transitive axiom set was exactly the three standard axioms. These final build logs supersede the running checkpoint's earlier counts.

| Manuscript | Existing Lean result | Exact scope |
|---|---|---|
| §9.5 | `IntervalProduct.Law.real_interval_product` | Every law with the specified hypotheses on a closed real interval with distinct endpoints has an endpoint-calibrated, continuous order isomorphism transporting that law to multiplication. `Probability.singleton_conjunction_no_endpoint_regraduation` rules out the singleton extension. |
| §17.2 | `PosteriorConclusion.exponential_posterior_ae`, `concentration_ae`, `finite_identifiable_posterior_ae` | Exponential total-variation concentration of observations' laws for the actual, unnormalised-likelihood posterior; concentration on *one label* when the true law has a unique label in a finite class. |
| §21.1 | `ReferenceFamilies.every_neighbourhood_ae` | Simultaneous concentration on every open neighbourhood of the true observation law, on one almost-sure event. |
| §21.6 and §25.1 | `ExactUnderdetermination.adaptive_odds_unchanged`, `MethodExtensions.empirical_quotient_descent` | Equivalent observation histories preserve defined prior odds, and invariant readouts factor through equivalence. This is not by itself a limiting posterior over all measurable label events. |

## The extra statement

Let `q(x)` be the finite-alphabet observation law of label `x`, let `p` be the true law, and put `F = {x : q(x) = p}`. Assume the prior gives `F` positive mass and that the image of `q` is finite. The label space can be infinite or nonatomic. The joint sampling hypotheses are those of §17.2: measurable first observation, pairwise independence and identical distributions, with a measurable probability law for each label. The likelihood is exactly the product and the posterior is exactly the integral ratio already used in §17.2.

* At every sample size, within `F`, posterior proportions coincide with prior proportions. This follows by pulling a **constant likelihood** out of two integrals, not by taking a pointwise density or dividing by a possibly absent label.
* With positive evidence, for every measurable event `S`, the posterior error against the prior conditioned on `F` is at most the posterior mass of `Fᶜ`. The bound is sharp, by taking `S = Fᶜ`.
* The separation of the true observation law from the other distinct laws comes from finiteness of the **image**, not of the label space. §17.2 therefore gives uniform convergence for every label event, simultaneously almost surely, to `π(S ∩ F) / π(F)`. For some `d>0`, the eventual error is at most `exp(−n d² / 8) / π(F)`.
* Two uniform Boolean labels emitting the same single symbol each retain posterior 1/2 for every sample size. A point mass cannot be inferred from consistency or concentration of the observational law alone.

This is a bounded corollary joining §§17.2 and 21.6; it is not an omitted manuscript theorem and does not increase the 87-claim count. Positive fibre mass and finite observational image are sufficient for this result, not claimed necessary. KL support alone does not license conditioning on a zero-mass exact fibre.

## Verification

See README.md and BUILD.log. This is a new corollary of the revised manuscript, not a change in its count. `exact_event_error` formally proves the supremum over all measurable label events is attained on the complement of the fibre.
