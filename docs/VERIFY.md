# Read and verify Intelligent Epistemology

[The proof guide](CASCADE.md) lists the order of the arguments and the assumptions used at each step.

| If you want to… | Start here |
| --- | --- |
| Work through the coin example | [Reader notebook](../notebooks/read-intelligent-epistemology.ipynb). Run all cells in a CPU Python 3 runtime. The examples use only Python's standard library. |
| Verify the dated 10 December 2026 release in Colab | [Open in Colab](https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/verify-intelligent-epistemology.ipynb) or [download the notebook](../notebooks/verify-intelligent-epistemology.ipynb). For an offline run in a local Jupyter kernel, also place the [dated source ZIP](https://tfp.ii.inc/papers/intelligent-epistemology-2026-12-10-source.zip) in the working directory before running steps 1–2. |
| Inspect the proof of a particular claim | [Claims ledger](../manuscript/CLAIMS.md), [numbered Lean map](../manuscript/lean/PaperMap.lean), and [Lean companion map](../manuscript/lean/CompanionMap.lean). |

The reader notebook illustrates the argument; it does not verify any Lean declaration. Quick verification checks the release files and the links between the paper and Lean without running Lean. Poppler's `pdftotext` enables the additional check of rendered heading order. The PDF's checksum is checked even without Poppler.

## From a local checkout

In the repository root, with Python 3:

```sh
python3 verify.py
python3 -B -m unittest discover -s tests -v
```

For full manuscript verification, [install elan](https://github.com/leanprover/elan) if you do not have it, and make sure its `lake` command is on your PATH. From the repository root:

```sh
(cd manuscript/lean && lake exe cache get)
python3 verify.py --kernel
```

A clean installation needs network access for the pinned dependencies. The checked manuscript uses Lean 4.34.1 and Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The command builds the project, audits its axiom dependencies, and compares the Lean signatures with both checked maps. Look for `PASS: full kernel replay` before treating the Lean run as complete.

The claim map covers **87 numbered mathematical statements** with their local hypotheses; the internal companion map has **13 separate endpoints**. The [standalone posterior-fibre project](../posterior-fibre/README.md) has a separate build. Historical discussion and philosophical arguments are not certified by the Lean build.

The unnumbered §22.1 calibration example is checked by `Foundation.KnowledgeWitness.ActualSuccess.actual_success_fibre` and `same_channel_distinct_attribution`. Its proof receipt is `manuscript/verification/gettier-route-lean.log`. The 87 numbered results and 13 companion signatures are unchanged.
