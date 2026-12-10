# Whole-paper Lean scope stress test

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

Baseline: the local revised paper and source at a623d83. Constructed as a
separate review branch; no change to the archival release or the book.

- All 87 numbered results are locked by exact statement body and ordered
  Lean references. The lock does not infer semantic equivalence from
  matching headings. The new gate also checks a fresh transcript of the
  elaborated signatures against the reviewed signature receipt.
- Corollary 2.2 needed one semantic premise made explicit. Syntactic
  consistency of an object-language sentence is not truth of its content
  in the consequence structure being discussed. The revised statement,
  an axiom-free Lean proof, and an axiom-free countermodel that removes
  soundness all agree. Proposition 19.1 uses the direct existential
  witness, not a proof of substantive beliefs from MU.
- The finite mathematical Gettier separation now has three new axiom-free
  declarations: a shared positive reading can certify truth in the
  actual world while missing a relevant false rival; narrowing the
  relevant class preserves the stated robustness test; an explicit
  two-world countermodel realizes the separation. The paper's account
  of knowledge as a whole is still a philosophical proposal.
- The classical benchmark scope remains named, not supplied by the
  existential alone: joint realizability/scale in §§8–9, exact
  branch accounting in §10.5, supported convex projection in §12,
  positive prior support and the sampling model in §§17 and 21,
  observable identifiability rather than guaranteed learning in §25,
  and a shared prior with a positive common-knowledge region in §27.
  The original correction ledger records specific failed weakenings.
- The stricter audit includes unused proof-bearing definitions and
  opaque declarations as well as local theorems. Mutation controls
  reject a local axiom and an otherwise unused definition that imports
  a nonstandard axiom. The shipped proofs use ordinary model
  definitions; these are not logical axioms. No new definitions are
  needed for the five added mathematical witnesses.
- A fresh, warning-free Lean 4.34.1 replay rebuilt all 62 local
  Foundation modules with pinned Mathlib. The audit checked 1,169
  project theorems and 501 definitions or opaque declarations; only
  `propext`, `Classical.choice`, and `Quot.sound` occur transitively.
  The fresh PaperMap transcript equals the reviewed signature receipt
  byte for byte. The successful positive and rejecting mutation
  controls were repeated using the shipped auditor. `python3 verify.py`
  checks package bytes, printed numbering, and the scope lock;
  `python3 verify.py --kernel` also requests the standard Lake replay.
