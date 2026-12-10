import Thermodynamics.CascadeEntry

open scoped BigOperators
namespace Sphere.Thermodynamics
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The dimensionless energy readout carried by an already specified
full-support comparison. No numerical Hamiltonian is used here. -/
def inferredEnergy (μ p : ι → ℝ) (i : ι) : ℝ := Real.log (μ i / p i)

omit [Nonempty ι] in
theorem recover_comparison_by_tilt (μ p : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (hp : ∀ i, 0 < p i) (np : ∑ i, p i = 1) :
    gibbs μ (inferredEnergy μ p) 1 = p := by
  have atom (i : ι) : μ i * Real.exp (-1 * inferredEnergy μ p i) = p i := by
    rw [neg_one_mul, inferredEnergy, Real.exp_neg, Real.exp_log (div_pos (hμ i) (hp i))]
    field_simp [(hμ i).ne', (hp i).ne']
  funext i
  unfold gibbs partition
  simp_rw [atom, np, div_one]

theorem energy_fibre_is_translation (μ p E : ι → ℝ)
    (hμ : ∀ i, 0 < μ i) (hp : ∀ i, 0 < p i) (np : ∑ i, p i = 1) :
    gibbs μ E 1 = p ↔ ∃ c : ℝ, ∀ i, E i = inferredEnergy μ p i + c := by
  constructor
  · intro h
    refine ⟨-Real.log (partition μ E 1), fun i => ?_⟩
    have hh : p i = gibbs μ E 1 i := (congrFun h i).symm
    unfold inferredEnergy
    nth_rw 1 [hh]
    rw [gibbs, Real.log_div (hμ i).ne'
      (div_ne_zero (mul_ne_zero (hμ i).ne' (Real.exp_ne_zero _))
        (partition_positive μ E 1 hμ).ne'),
      Real.log_div (mul_ne_zero (hμ i).ne' (Real.exp_ne_zero _))
        (partition_positive μ E 1 hμ).ne',
      Real.log_mul (hμ i).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  · rintro ⟨c,h⟩
    funext i
    have shift : (fun j => E j - c) = inferredEnergy μ p := by
      funext j
      rw [h j, add_sub_cancel_right]
    rw [GroundLimit.gibbs_shift μ E 1 c i, shift, recover_comparison_by_tilt μ p hμ hp np]

omit [Fintype ι] [Nonempty ι] in
theorem same_mean_not_same_energy_problem :
    ¬ ∃ p : Bool → ℝ,
      mean p (fun i : Bool => if i then 1 else 0) = 1/4 ∧
      mean p (fun i : Bool => if i then 2 else 0) = 1/4 := by
  rintro ⟨p,h₁,h₂⟩
  simp [mean] at h₁ h₂
  linarith

omit [Nonempty ι] in
theorem reset_law (p q : ι → ℝ) (np : ∑ i, p i = 1) :
    channel (fun _ j => q j) p = q := by
  funext j
  simp [channel, ← Finset.sum_mul, np]

/-- Even an admissible stochastic reset need not have the Second Law
property when the chosen equilibrium is not its invariant law. -/
theorem reset_raises_equilibrium_gap (μ E q : ι → ℝ) (β : ℝ)
    (hμ : ∀ i, 0 < μ i) (hq : ∀ i, 0 ≤ q i) (nq : ∑ i, q i = 1)
    (hne : q ≠ gibbs μ E β) :
    kl (gibbs μ E β) μ + β * mean (gibbs μ E β) E <
      kl (channel (fun _ j => q j) (gibbs μ E β)) μ +
        β * mean (channel (fun _ j => q j) (gibbs μ E β)) E := by
  rw [reset_law _ _ (gibbs_sum μ E β hμ)]
  exact gibbs_unique q μ E β hq hμ nq hne

#print axioms recover_comparison_by_tilt
#print axioms energy_fibre_is_translation
#print axioms same_mean_not_same_energy_problem
#print axioms reset_raises_equilibrium_gap
end
end Sphere.Thermodynamics
