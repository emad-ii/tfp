# Thermodynamics: one exchange, four laws

[Start with the four-page illustrated paper](one-exchange-four-laws.pdf) · [Lean](OneExchange.lean) · [Verified receipt](one-exchange-receipt.json)

Two equal-gap systems swap states with probability `s`. Lean checks the marginals, zero flow iff the calibrated odds agree, exact joint energy balance, and positivity after every finite sequence of active warm contacts. It also checks the exact rational-count form of the quantitative bound: after contact the relative entropy to the bath is at most `1−s` of its previous value. The paper explains the real-valued cold limit and the physical heat/work convention in prose.

## The Thermal Family Without a Preparation

[Read the note](thermodynamics.pdf) · [Proof map](thermodynamics-proof-map.pdf) · [Lean](ThermalFamily.lean) · [Claim map](CLAIM-MAP.md)

A common rule for composing energy comparisons determines the Gibbs family on a finite energy grid. No prepared distribution or prescribed mean enters the argument. The family applies to different spectra and reference readings; it does not select them or fix a numerical temperature.

Lean checks the rational-grid determination, product weights, exact energy balance, the free-energy criterion, and the cold endpoint. The note gives the extension to real marks and the cold-limit bound as written arguments.

With Python 3 and elan on PATH, run from the repository root:

    python3 examples/thermodynamics/replay_native.py
    python3 examples/thermodynamics/controls.py
    python3 examples/thermodynamics/replay_native.py --one-exchange
    python3 examples/thermodynamics/one_exchange_controls.py

The replay builds with Lean 4.34.1, audits the declarations in an initially empty kernel, and reloads the verified image. See the [kernel receipt](native-receipt.json) and [file hashes](SHA256SUMS).
