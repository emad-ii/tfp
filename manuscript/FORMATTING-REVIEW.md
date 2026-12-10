# Manuscript and Lean reader check

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../docs/VERIFY.md).

The 87 named mathematical statements keep their original kind, number, title, and order. The crosswalk now tests those exact fields and compares the rendered PDF rather than checking only integer labels. The Lean entry point starts at MU and the first numbered statement links directly to the shared core paragraph that follows it. The two shared core source files are byte-for-byte unchanged.

The only mathematical wording changes are local. The finite Boolean domain now states the actual positive refinement convention and identifies monotone dense sections, not independently supplied strictness, as the continuity input. The accounting definition names the finite supported transition and exact final-state weights. The printed KL proof uses the same sufficient-binary-readout, logarithm, and diagonal comparison as Lean, eliminating the previous continuity detour and applying to all dominated finite laws. No new conjecture or premise is introduced.

The scope ledger accompanies the mathematical statements. The report does not treat typography, narrative commentary, or social and philosophical applications as extra kernel theorems.
