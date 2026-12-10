# Build evidence

The canonical release consists of the [paper](Intelligent%20Epistemology.pdf),
its TeX source, the [Lean sources](../proof/), and the
[paper-to-Lean map](CLAIMS.md). The [release guide](../docs/VERIFY.md) documents
the command-line and Colab checks. The manifest and notebook pin the exact
paper and proof bundle. The kernel receipt checks the declaration closure
of the ten numbered results, the finite odds supplement, and the paired-mark supplement.

The checked closure uses Lean’s type theory but has no dependencies on
propositional extensionality, classical choice, quotient soundness or custom
axioms. No Mathlib installation is needed for this verification. The proof
uses the stated mathematical premises of each result. MU is an object-level
statement; it does not replace the proof assistant’s rules.

Files under audits/, lean/, optional/ and verification/ preserve earlier
working material, including results checked with Mathlib and its standard
axioms. They are not the canonical verification path.
