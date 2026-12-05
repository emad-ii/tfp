# Build evidence

The package contains the revised manuscript and its generated PDF, the complete project-owned Lean sources (the pinned Lean toolchain and mathlib are external dependencies), a numbered signature index, a scope ledger, and a change record. The historical publication, earlier partial bundles and compiled dependency caches are not part of it.

Reproduce the build using the commands in README.md, then run `python3 verification/check_map.py`. That script matches the kind, number and title of each LaTeX heading against the checked ledger and Lean index; with pdftotext it checks the rendered PDF headings in order; it also checks every local Foundation module is reachable from the aggregate target. This mechanical correspondence does not establish semantic equivalence by itself. The statement and hypothesis comparisons behind it are recorded in CLAIMS.md and CORRECTIONS.md. Some printed interpretations explain the mathematics rather than being additional formal statements.

The proof uses Lean’s ambient type theory. The allowed transitive library axioms are propositional extensionality, classical choice and quotient soundness. MU is an object-level proposition, not a new kernel axiom replacing all of the proof assistant’s logic. See verification/final-working-axioms.log for the measured declarations and exact axiom list.

The working notes under audits/ document intermediate findings. Where an
earlier note called a result partial or used a longer proof route, the
current paper, scope ledger and final verification logs supersede it.
