# Verify Intelligent Epistemology

[Open the verification notebook in Colab](https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/verify-the-cascade.ipynb) or run the checks locally:

    python3 verify.py
    python3 verify.py --kernel

The quick check compares the canonical paper, notebook bundle and exact proof sources against the release manifest and kernel receipt. The full check requires Python 3 and [elan](https://github.com/leanprover/elan) with Lean 4.34.1. It compiles the sources in fresh directories, checks that the standard Lean axioms are absent, and independently reloads the audited kernel image. No Mathlib installation is needed for the canonical paper.

The proof covers the [ten results listed in the paper](../manuscript/CLAIMS.md), with their stated premises. Zero axiom dependencies is a property of the audited Lean declaration closure, not the removal of the hypotheses in those theorem statements. The audit does not verify philosophical interpretation or claim a theorem about infinite sampling. The [thermodynamics example](../examples/thermodynamics/README.md) has its own independently replayable Lean verification.

The [finite odds supplement](../manuscript/CLAIMS.md#supplement-softmax-before-kl) and the [paired-mark supplement](../manuscript/CLAIMS.md#supplement-the-cost-of-a-paired-mark) are also included in the same kernel audit.
