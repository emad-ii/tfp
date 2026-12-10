# Four finite thermodynamic laws

[Read the three-page note](thermodynamics.pdf) · [Open the proof map](thermodynamics-proof-map.pdf) · [Read the Lean proof](NativeThermodynamics.lean)

A two-level preparation determines the inverse-temperature ratio and the normalized Gibbs law. One Lean theorem carries that same law through product composition, exact energy conservation and isolation, the free-energy criterion, and the ground-state limit. The model uses the stated energy gap, reference and preparation; it does not select a physical spectrum.

[Paper-to-Lean map](CLAIM-MAP.md) · [Fresh kernel receipt](native-receipt.json)

## Reproduce the check

With Python 3 and elan installed, run from the repository root:

    python3 examples/thermodynamics/replay_native.py

The script compiles the example and its dependencies using Lean 4.34.1, checks the declaration closure in an initially empty kernel, and reloads the verified image in another process. It requires no Mathlib. The earlier real-valued comparison sources are retained in [Thermodynamics](Thermodynamics); they are not used by this example.
