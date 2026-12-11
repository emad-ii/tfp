# Thermodynamics: paper-to-Lean map

| Step | Lean declaration | Scope |
| --- | --- | --- |
| Relative response | [response_determined, every_rate_admitted](ThermalFamily.lean) | A common multiplicative response on integer marks equals powers of its one-step ratio. Every positive rational ratio is permitted. |
| Zeroth | [combined_weight](ThermalFamily.lean) | Additive energy grades, a product reference and a common ratio. Normalization and the converse for nonconstant energy grades are written in the note. |
| First | [energy_balance_iff](ThermalFamily.lean) | Every weighted input ledger balances exactly when each allowed source row balances. Distinguishing heat and work requires a physical protocol. |
| Second | [free_energy_iff](ThermalFamily.lean) | Relative free energy cannot increase for any rational input iff the transition fixes the full-support equilibrium. |
| Third | [cold_ground, cold_excited, warm_supported](ThermalFamily.lean) | At the zero-response endpoint only the minimum grades retain weight. Positive responses retain full reference support. The real limiting bound is written in the note. |
| Combined result | [thermal_cascade](ThermalFamily.lean) | The equilibrium in the stationarity test uses the determined response and reference. The balance test uses the same energy grades. |

[Exact replay receipt](native-receipt.json) · [Run the audit](README.md)

## Illustrated proof: One Exchange, Four Laws

| Step | Lean declaration in [OneExchange.lean](OneExchange.lean) | Scope |
| --- | --- | --- |
| Exchange | `exchange_count`, `upperA_exchange`, `upperB_exchange` | The same coin-weighted joint swap gives both marginal updates, without assuming independence of A and B. The probability writeup normalizes the integer weights. |
| Zeroth | `positive_flow_iff`, `zero_heat_iff_same_odds` | Active contact and a common measured gap; equality of odds characterizes zero flow. |
| First | `swap_preserves_energy_grade`, `opposite_mean_balances` | Exact joint energy balance. The heat/work differential is a written calculation for the stated protocol. |
| Second | `bath_mix_contraction` | Exact rational-count version of the sharper bound, inherited from the existing chain rule and data processing; the paper writes its logarithmic form. |
| Third | `finite_warm_contacts_preserve_positive` | Any finite sequence of active warm contacts keeps a positive excitation count. The real exponential cold-limit bound is written, not certified by this step. |

[Illustrated PDF](one-exchange-four-laws.pdf) · [Zero-axiom replay receipt](one-exchange-receipt.json)
