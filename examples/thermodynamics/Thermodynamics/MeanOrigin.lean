import Thermodynamics.CascadeEntry

open scoped BigOperators
namespace Sphere.Thermodynamics
noncomputable section

/-- The finite report is fixed by its values on individual states and
by respecting linear aggregation of weighted records. -/
theorem linear_report_eq_mean {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (R : (Ω → ℝ) →ₗ[ℝ] ℝ) (E : Ω → ℝ)
    (points : ∀ i, R (Pi.single i 1) = E i) (p : Ω → ℝ) :
    R p = mean p E := by
  have basis : (∑ i, p i • Pi.single i (1 : ℝ)) = p := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    R p = R (∑ i, p i • Pi.single i 1) := congrArg R basis.symm
    _ = mean p E := by simp [map_sum, points, mean]

/-- A calibrated preparation supplies the report class; its numeric mean is
an output of the report and need not be an independent parameter. -/
theorem report_fibre_is_mean_fibre {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (R : (Ω → ℝ) →ₗ[ℝ] ℝ) (E : Ω → ℝ)
    (points : ∀ i, R (Pi.single i 1) = E i) (p q : Ω → ℝ) :
    R p = R q ↔ mean p E = mean q E := by
  rw [linear_report_eq_mean R E points p, linear_report_eq_mean R E points q]

/-- Same counting reference and same two energies, with two distinct
admissible means in the positive-temperature branch. -/
theorem fixed_spectrum_does_not_fix_mean :
    let E : Bool → ℝ := fun i => if i then 1 else 0
    let μ : Bool → ℝ := fun _ => 1/2
    (∃ i, E i < 1/4) ∧ (1/4 : ℝ) < mean μ E ∧
    (∃ i, E i < 1/3) ∧ (1/3 : ℝ) < mean μ E ∧ (1/4 : ℝ) ≠ 1/3 := by
  dsimp [mean]
  refine ⟨⟨false, by norm_num⟩, ?_, ⟨false, by norm_num⟩, ?_, by norm_num⟩
  all_goals norm_num [Fintype.sum_bool]

#print axioms report_fibre_is_mean_fibre
#print axioms fixed_spectrum_does_not_fix_mean
end
end Sphere.Thermodynamics
