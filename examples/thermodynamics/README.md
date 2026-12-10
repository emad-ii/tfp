# The Thermal Family Without a Preparation

[Read the note](thermodynamics.pdf) · [Proof map](thermodynamics-proof-map.pdf) · [Lean](ThermalFamily.lean) · [Claim map](CLAIM-MAP.md)

A common rule for composing energy comparisons determines the Gibbs family on a finite energy grid. No prepared distribution or prescribed mean enters the argument. The family applies to different spectra and reference readings; it does not select them or fix a numerical temperature.

Lean checks the rational-grid determination, product weights, exact energy balance, the free-energy criterion, and the cold endpoint. The note gives the extension to real marks and the cold-limit bound as written arguments.

With Python 3 and elan on PATH, run from the repository root:

    python3 examples/thermodynamics/replay_native.py
    python3 examples/thermodynamics/controls.py

The replay builds with Lean 4.34.1, audits the declarations in an initially empty kernel, and reloads the verified image. See the [kernel receipt](native-receipt.json) and [file hashes](SHA256SUMS).
