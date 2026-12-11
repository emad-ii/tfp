# The First Principle

By Emad Mostaque. This repository contains *Intelligent Epistemology*, the companion paper to [The First Principle](https://tfp.ii.inc/), and its Lean formalization.

The paper starts from the possibility of consistent inference. It asks what follows from a given set of grounds. Sometimes that is a single answer; sometimes several answers remain possible. The paper applies the same method to probability, relative entropy, and how we revise beliefs when new information arrives.

[Download the book (EPUB)](https://raw.githubusercontent.com/emad-ii/tfp/main/book/the-first-principle.epub) ([SHA-256](book/SHA256SUMS)) · [Read the paper (PDF)](manuscript/Intelligent%20Epistemology.pdf) · [Open the 20-slide presentation](presentation/README.md) · [Read the proof guide](docs/CASCADE.md) · [Run the Lean checks](docs/VERIFY.md)

![The proof runs from the possibility of consistent inference to the complete-answer method, then to probability, relative entropy, and belief revision under the stated conditions.](docs/diagrams/cascade.svg)

## An example

Suppose two mechanisms both predict a fair coin. No sequence of heads and tails can distinguish them, even if the observations are enough to identify the coin’s bias. In the notebook, you can change the sequence of flips and then try a second measurement that does distinguish the mechanisms.

[![Open in Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/read-intelligent-epistemology.ipynb) · [Download the notebook](notebooks/read-intelligent-epistemology.ipynb)

## Formal verification

Lean checks the **ten results in the paper's verification section and two supplements** under their stated conditions, with zero axiom dependencies. The paper discusses the philosophical arguments and wider mathematical background separately. The [finite odds supplement](manuscript/CLAIMS.md#supplement-softmax-before-kl) checks the discrete softmax argument before any cost is introduced. The [paired-mark supplement](manuscript/CLAIMS.md#supplement-the-cost-of-a-paired-mark) identifies the finite KL cost from two readings of the same count event.

[Paper-to-Lean map](manuscript/CLAIMS.md) · [Verification guide](docs/VERIFY.md) · [Release files](docs/RELEASE.md)

[![Open verification in Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/verify-the-cascade.ipynb)

## Worked example: thermodynamics

[One Exchange, Four Laws (illustrated)](examples/thermodynamics/one-exchange-four-laws.pdf) · [General finite-family proof](examples/thermodynamics/thermodynamics.pdf) · [Lean and verification](examples/thermodynamics/README.md)

Two equal-gap systems sometimes exchange their states. The same rule gives a zero-flow test for equal temperatures, exact energy balance, decreasing free energy, and a precise limit on cooling by warm contacts. The general proof determines the finite Gibbs family without a prescribed mean; it does not select a physical spectrum or temperature. Lean checks the finite and rational-count results with zero axiom dependencies.

## Citation

Emad Mostaque. *Intelligent Epistemology: MU and Epistemic Zero*. Intelligent Internet, 2026. [Canonical paper](https://github.com/emad-ii/tfp/blob/main/manuscript/Intelligent%20Epistemology.pdf).

```bibtex
@techreport{mostaque2026intelligentepistemology,
  author      = {Mostaque, Emad},
  title       = {Intelligent Epistemology: {MU} and Epistemic Zero},
  institution = {Intelligent Internet},
  year        = {2026},
  url         = {https://github.com/emad-ii/tfp/blob/main/manuscript/Intelligent%20Epistemology.pdf}
}
```

---

*Made with Gemini Neon and GPT 6.2 Astra.*
