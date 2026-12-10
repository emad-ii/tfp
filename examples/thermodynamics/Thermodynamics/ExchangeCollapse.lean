import Thermodynamics.CascadeEntry

namespace Sphere.Thermodynamics

/-- The sole nontrivial three-level exchange requires both the additive
conserved charge and log relative weights to be affine in the same level
index. The scalar maps need not be given labels in advance. -/
theorem three_level_exchange_line (f : Fin 3 → ℝ) :
    f 0 + f 2 = 2 * f 1 ↔ ∃ a b : ℝ, ∀ i : Fin 3, f i = a + b * (i.val : ℝ) := by
  constructor
  · intro h
    refine ⟨f 0, f 1 - f 0, ?_⟩
    intro i
    fin_cases i
    · norm_num
    · norm_num
    · norm_num
      linarith
  · rintro ⟨a,b,h⟩
    rw [h 0, h 2, h 1]
    norm_num
    ring

/-- Product-rule balance in the sole exchange gives a geometric
density-ratio sequence. This derives an exponential *family*; it
does not set its slope or assume a Gibbs state. -/
theorem three_level_product_balance (r : Fin 3 → ℝ) (p : ∀ i, 0 < r i)
    (h : r 0 * r 2 = r 1 ^ 2) :
    ∃ a b : ℝ, ∀ i : Fin 3, r i = Real.exp (a + b * (i.val : ℝ)) := by
  have sumlog := congrArg Real.log h
  have line : Real.log (r 0) + Real.log (r 2) = 2 * Real.log (r 1) := by
    rw [Real.log_mul (p 0).ne' (p 2).ne', Real.log_pow] at sumlog
    exact sumlog
  obtain ⟨a,b,hab⟩ := (three_level_exchange_line (fun i => Real.log (r i))).mp line
  refine ⟨a,b,fun i => ?_⟩
  rw [← hab i, Real.exp_log (p i)]

#print axioms three_level_exchange_line
#print axioms three_level_product_balance
end Sphere.Thermodynamics
