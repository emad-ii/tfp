# Intelligent Epistemology: whole-paper stress test

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

Baseline: the 84-page audited manuscript and Lean map at 9b328c2.
Controlled Discovery used three independent Ultra manuscript passes
(1–10, 11–18, 24–33) and a direct reconstruction of 19–23.
A separate blind First Principle pass read the original paper, without
the proposed revisions. It independently reproduced the reference,
finite calibration, convergence, quotient and dominated-update issues.
It found no need to replace the core conditional determination.

## What actually changed

1. **Dependence ≠ warrant (abstract, §3, norms).** A constant wrong
   output is invariant on every fibre. A constant supported output
   passes the same structural test and the additional warrant test.
   The text now says which is proved by the factorization.
2. **Invariance before quotient (§11).** Every \(e^{ax}dx\) spans a
   translation-invariant ray; only \(a=0\) is an invariant measure.
   This difference changes the prior even after normalizing on a
   finite interval. The definition now matches the exact-invariance
   hypothesis used in the existing Lean and Haar argument.
3. **Rich calibration, finite application (§§8–9).** The fair two-atom
   example has only 0, 1/2 and 1 as event probabilities. On the
   ambient atomless interval, nested intervals realize any admissible
   split; restriction to the cells of a finite partition recovers a
   calibrated finite law. The manuscript now explicitly changes
   domain at that bridge, rather than claiming density on the partition.
4. **Observable convergence can be stronger (§17).** Learn the law
   using positive prior mass in every KL neighbourhood, even if no
   exact-law candidate is in the model list. Recovering a true label
   is stronger and needs representation and discrimination. The
   numbered theorem already gives the observable-law result.
5. **See the exact domain (§§11, 15, 16, 22, 25, 27).** Finite type counts
   can reverse the entropy-rate ranking. Gibbs choice does not require
   a prior update. The binary accuracy formula now uses specificity
   on false items. Conditional probability one requires a supported
   premise. Route safety with fixed positive acceptances differs from
   full discrimination over every relevant alternative. Likelihood
   reweighting preserves prior-null events; a singular observation
   need not. Conditional predictive irrelevance includes the actual
   report among the conditioning variables.
6. **A worked application, not an added doctrine (§22).** P64 supplies
   the exact binary accuracy fibre and the limits of using repeated
   reports. Its independent agent and Lean checks distinguish a true
   positive calibration from a same-record correlated-error rival.

## What survives

| Sections | Disposition |
|---|---|
| 1–2 | Direct existence of consistent inference in the written class, with the soundness condition on denial retained. No premise-free derivation of substantive beliefs. |
| 3–7 | Dependence, warrant and exhaustion are distinct. A declared output class without a fixed representative need not be a single symmetry orbit. The conditional method, problem anatomy, and distinctions survive. |
| 8–10 | Ambient richness is needed for the operational probability characterization; finite additivity, calibrated multiplication, and the supported KL accounting result survive. |
| 11–15 | Strictly invariant reference, attained minimum and stated retention determine the scoped outputs. Repaired exact finite-type claim and dependency diagram. The same KL projection applies to two questions with different references. |
| 16–18 | Fixed accuracy convention and null-event qualifier; stronger predictive limit stated without claiming recovery of a latent label. |
| 19–20 | Keep direct grounding, rule-use and evidence/action separation. The existing trilemma wording distinguishes possibility of inference from justification of a substantive belief; finite continuation remains a family. |
| 21–23 | The induction theorem remains model- and support-relative; confirmations use a likelihood, not logical form alone. Gettier remains a route-integrity reconstruction. Exact one-sided transfer and calibration are checked companion results. |
| 24–26 | Falsification, empirical equivalence and bounded access stand on their stated assumptions. Continuous conditioning needs the supported or almost-everywhere qualifications. No new uniqueness claim for a model beyond its empirical class. |
| 27–29 | Aumann, calibrated testimony and causal identification retain their conditions. Credibility irrelevance conditions on report as well as context. The scientific-method synthesis is interpretation. |
| 30–33 and conclusion | Value and costs govern action; epistemic norms are constitutive of the stated practice, not unconditional moral duties. The value and knowledge proposals have no extra kernel claim. |

## Verification

The edited TeX passes the original lock: all 87 mathematical statement
bodies and 214 ordered Lean references are byte-for-byte unchanged.
Selected existing Lean declarations were re-elaborated by the Ultra
audits with the pinned toolchain. The two new companion proof files
are recorded separately in the research edition, not counted among
the 87. The candidate PDF rebuilt to 84 pages; the changed architecture
figure was inspected. Not a fresh full dependency rebuild. No changes
to the released paper, book, public site, or audited source baseline.

## Integrated release staging

The final source branch includes four new Foundation modules and a
separate companion signature map of 13 checked endpoints. A fresh local
rebuild replayed all 65 Foundation submodules and their root entry point against pinned Lean 4.34.1
and the pinned Mathlib cache, with warnings as errors. The strict audit
counted 1,182 theorems and 501 definitions or opaque declarations, with
only standard axioms; the 87 numbered signatures remain byte-identical.
The two extra reference controls verify the translated exponential
density and require a zero exponent for exact invariance. No public
release or deployment occurred during this check.
