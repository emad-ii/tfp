> Historical material for the dated release. The current paper uses the [finite Lean verification](../docs/VERIFY.md).

# What the posterior learns when labels are indistinguishable

For labels that give the same observation law, the likelihood is constant. The posterior thus retains the prior proportions inside that class. If the true class has positive prior mass and there are only finitely many distinct observation laws, the posterior on **every measurable event of labels** converges, uniformly and exponentially almost surely, to its prior conditioned on the true class. There may be infinitely many labels.

Start with [the new proof](Foundation/PosteriorFibre.lean). `exact_event_error` identifies the exact total variation error at each positive-evidence step: it is the remaining posterior probability outside the true class. `finite_image_exponential_ae` bounds it. `duplicate_labels` is the two-label negative control. [Claim map](CLAIM-MAP.md).

### Check it

With the Lean version manager (elan) installed, from this directory:

```sh
lake exe cache get
lake build Foundation.PosteriorFibre
```

The first command obtains the existing Mathlib cache; it needs network access on a clean install. Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` are pinned. This package includes the 17 upstream project modules actually imported, no manuscript, old drafts or other project checkout required. `Foundation.lean` also exposes the result through an ordinary `import Foundation`.

### Verification performed here

The new file was checked against the original pinned, prebuilt project modules, with warnings as errors, two threads and a 6,000 MB cap. All ten new declarations print only `propext`, `Classical.choice`, `Quot.sound`. The bundled upstream sources are byte-identical copies of the checked revision. The targeted check and audit took 7.18 seconds warm; this is not a cold install/build time. No fresh online dependency fetch or clean build of this ZIP is claimed. See [receipt](BUILD.log) and `SHA256SUMS.txt`.
