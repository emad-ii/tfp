# Claim map

The [capstone](NativeThermodynamics.lean) is NativeThermodynamics.preparation_cascade. Its dependencies were replayed in an initially empty Lean kernel with zero axioms.

| Paper | Checked component and scope |
| --- | --- |
| Preparation, mean and temperature | mean_determines_law, exact_equilibrium, gibbs_from_report, inverse_temperature_unique. Exact rational mean on two energy levels, at every positive count scale. The inverse-temperature coordinate is its uniquely determined odds ratio. |
| Zeroth | product_equilibrium. Product reference, additive energy and a shared temperature ratio. |
| First | energy_balance, isolated_iff. Finite-flow balance. Every preparation conserves energy iff both cross-level transition counts vanish. |
| Second | free_energy_iff. The normalized KL gap never increases for any input iff the rational stochastic matrix preserves Gibbs. |
| Third | cooling. Positive excited weight at every finite step of the doubled-odds family, with a bound that vanishes as the step grows. |

See the [source](NativeThermodynamics.lean) for exact premises and the [receipt](native-receipt.json) for the audit.
