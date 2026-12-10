import Thermodynamics.StructuralStress
open scoped BigOperators
namespace Sphere.Thermodynamics
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem log_gibbs_readout (μ E : ι → ℝ) (β : ℝ) (hm : ∀ i, 0 < μ i) (i : ι) :
    Real.log (gibbs μ E β i) =
      Real.log (μ i) - β * E i - Real.log (partition μ E β) := by
  rw [gibbs, Real.log_div (mul_ne_zero (hm i).ne' (Real.exp_ne_zero _))
    (partition_positive μ E β hm).ne', Real.log_mul (hm i).ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring

/-- Two calibrated inverse temperatures cancel the unknown common reference,
leaving the unique energy differences. No numeric energies are provided. -/
theorem two_temperatures_recover_energy_gap (μ E : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (β₁ β₂ : ℝ) (hβ : β₁ ≠ β₂) (i j : ι) :
    E i - E j =
      ((Real.log (gibbs μ E β₁ i) - Real.log (gibbs μ E β₁ j)) -
        (Real.log (gibbs μ E β₂ i) - Real.log (gibbs μ E β₂ j))) / (β₂ - β₁) := by
  simp_rw [log_gibbs_readout μ E _ hμ]
  apply (eq_div_iff (sub_ne_zero.mpr hβ.symm)).mpr
  ring

theorem two_temperatures_force_same_gaps (μ ν E F : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (β₁ β₂ : ℝ) (hβ : β₁ ≠ β₂)
    (h₁ : gibbs μ E β₁ = gibbs ν F β₁)
    (h₂ : gibbs μ E β₂ = gibbs ν F β₂) :
    ∃ c : ℝ, ∀ i, E i = F i + c := by
  let j : ι := Classical.choice inferInstance
  refine ⟨E j - F j, ?_⟩
  intro i
  have h := two_temperatures_recover_energy_gap μ E hμ β₁ β₂ hβ i j
  rw [h₁, h₂, ← two_temperatures_recover_energy_gap ν F hν β₁ β₂ hβ i j] at h
  linarith

#print axioms two_temperatures_recover_energy_gap
#print axioms two_temperatures_force_same_gaps
end
end Sphere.Thermodynamics
