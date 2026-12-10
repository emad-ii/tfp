import Foundation.QuantitativeCascade
import Thermodynamics.FiniteCooling

open scoped BigOperators unitInterval
open Foundation.Information Foundation.Probability Foundation.ProbabilityExtensions

namespace Sphere.Thermodynamics
noncomputable section

/-- One direct entry from the public Intelligent Epistemology readout:
the permitted reference is the atom law of the supplied calibrated readout
rather than a second independently supplied distribution. The question only
asks for a retained finite energy readout and mean in the positive branch. -/
theorem mu_cascade_thermal_determination {Ω K : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {G : RefinementGrid unitInterval} {J : PartialJoin G}
    (B : ProductReadout J (Finset Ω) K) (current : K)
    (A : Accounting) (E : Ω → ℝ) (U : ℝ)
    (support : ∀ i, 0 < Foundation.QuantitativeCascade.atoms B current i)
    (below : ∃ i, E i < U)
    (above : U < mean (Foundation.QuantitativeCascade.atoms B current) E) :
    let μ := Foundation.QuantitativeCascade.atoms B current
    ∃! ans : ℝ × (Ω → ℝ),
      (0 < ans.1 ∧ mean (gibbs μ E ans.1) E = U) ∧
      (IsLaw ans.2 ∧ mean ans.2 E = U) ∧
      (∀ p, IsLaw p → mean p E = U → A.cost ans.2 μ ≤ A.cost p μ) ∧
      ans.2 = gibbs μ E ans.1 ∧ ThermalReadouts μ E ans.2 ans.1 := by
  exact mu_entails_finite_thermodynamics A _ E U support
    (Foundation.QuantitativeCascade.atoms_law B current).2 below above

#print axioms mu_cascade_thermal_determination
end
end Sphere.Thermodynamics
