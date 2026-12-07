# Intelligent Epistemology

**What can an observation actually distinguish?** Suppose two labels describe different mechanisms, but every sample has the same law under either label. More samples can identify the shared law without identifying the mechanism. The distinction is exact: within that class, the prior odds survive unchanged.

[Read the revised paper (PDF)](manuscript/Intelligent%20Epistemology.pdf) · [Find a numbered result](manuscript/CLAIMS.md) · [Read the posterior proof](posterior-fibre/Foundation/PosteriorFibre.lean)

## One experiment, two questions

Imagine three labels, A, B and C. A and B predict heads with probability ½; C predicts ¾. Assign prior masses ⅜, ⅛ and ½. After *any* string of flips, the posterior odds A:B are still 3:1: the common likelihood cancels. If the generating law is the fair coin and the flips are independent, the posterior mass on C goes to zero almost surely. The limiting posterior is **(¾, ¼, 0)**, not a choice between A and B.

Rotate the question. For predicting the next flip, A and B give one answer. For “which mechanism?”, the same evidence leaves two labels. An additional observation whose law differs between A and B can separate them; for instance, suppose a second instrument reads 0 on A and 1 on B. That is a different experiment, not a stronger inference from the original flips.

## From the observation back to the proof

| Question | Mathematical answer | Where to inspect |
|---|---|---|
| What does the manuscript derive? | 87 numbered results, each mapped to the declarations that discharge it and their local hypotheses. | [Claim ledger](manuscript/CLAIMS.md) and [Lean signatures in paper order](manuscript/lean/PaperMap.lean) |
| What survives every update? | Relative probabilities inside the true observational class, wherever the ratios are defined. | [Companion](posterior-fibre/Foundation/PosteriorFibre.lean): `within_fibre` |
| What is the worst error over all measurable label events? | Exactly the posterior mass outside the true class. The bound is attained: take the event “outside the true class”. | Same file: `exact_event_error` |
| When does that error vanish? | With positive prior mass on the true class, a finite image of observation laws and the specified sampling assumptions, eventually exponentially, almost surely. The label space need not be finite. | Same file: `finite_image_exponential_ae`; [hypotheses](posterior-fibre/CLAIM-MAP.md) |

The posterior companion brings together §§17.2 and 21.6 of the working revision. It is **not an 88th manuscript claim**. The mathematical claims have checked signatures; philosophical interpretation is read as argument. Neither package changes the archival publication.

## Verify

Run `python3 verify.py` from this directory. It checks both manifests, the agreement of all shared Lean sources and dependency pins, the exact worked example, and the numbered claim map. Install Poppler's `pdftotext` for the rendered-PDF check. This quick route verifies provenance and indexing; it does not run Lean.

To replay the kernel, follow the commands in the [manuscript build guide](manuscript/README.md) and [companion build guide](posterior-fibre/README.md). The manuscript's [recorded axiom audit](manuscript/verification/final-working-axioms.log) covers 1,154 project theorems; the [companion receipt](posterior-fibre/BUILD.log) covers its ten declarations. These are separate from the paper's count.

## Lean assumptions and checked scope

The [manuscript audit](manuscript/verification/final-working-axioms.log) and [posterior companion receipt](posterior-fibre/BUILD.log) list only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`, or a subset), with no custom axioms or unfinished-proof placeholders in the audited dependencies. Ordinary definitions name or package the mathematical objects; their checked bodies are not extra axioms. The theorem signatures state the mathematical hypotheses. The paper's numbered results, audited Lean declarations, and the posterior companion are counted separately.
