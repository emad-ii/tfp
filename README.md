# The First Principle

By Emad Mostaque. This repository contains *Intelligent Epistemology*, the companion paper to [The First Principle](https://tfp.ii.inc/), and its Lean formalization.

The paper starts from the possibility of consistent inference. It asks what follows from a given set of grounds. Sometimes that is a single answer; sometimes several answers remain possible. The paper applies the same method to probability, relative entropy, and how we revise beliefs when new information arrives.

[Download the book (EPUB)](https://raw.githubusercontent.com/emad-ii/tfp/main/book/the-first-principle.epub) · [Read the paper (PDF)](manuscript/Intelligent%20Epistemology.pdf) · [Open the 20-slide presentation](presentation/README.md) · [Read the proof guide](docs/CASCADE.md) · [Run the Lean checks](docs/VERIFY.md)

![The proof runs from the possibility of consistent inference to the complete-answer method, then to probability, relative entropy, and belief revision under the stated conditions.](docs/diagrams/cascade.svg)

## An example

Suppose two mechanisms both predict a fair coin. No sequence of heads and tails can distinguish them, even if the observations are enough to identify the coin’s bias. In the notebook, you can change the sequence of flips and then try a second measurement that does distinguish the mechanisms.

[![Open in Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/read-intelligent-epistemology.ipynb) · [Download the notebook](notebooks/read-intelligent-epistemology.ipynb)

## Formal verification

Lean checks the paper’s 87 numbered mathematical results under their stated hypotheses, along with 13 separately listed companion results. The audit finds only standard Lean axioms and checks for proof placeholders. The philosophical and historical arguments are in the paper.

[Paper-to-Lean map](manuscript/CLAIMS.md) · [Axiom audit](manuscript/verification/final-working-axioms.log) · [Replay Lean in Colab](https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/verify-intelligent-epistemology.ipynb) · [Local instructions](docs/VERIFY.md)

The repository also contains the [source of the book’s microsite](microsite/README.md) and the [posterior proof companion](posterior-fibre/README.md). To report a mismatch, include the paper section and the corresponding Lean declaration.
