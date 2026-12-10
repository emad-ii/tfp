import Foundation.PosteriorObservedSupport

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators
open Foundation.PosteriorKLSupport

namespace Foundation.PosteriorLikelihoodGap

/-- The pathwise finite KL gap controls the numerator on the supported
branch. Positivity of the candidate is required only at observed cells. -/
theorem sum_log_ratio_eq_KL_gap {A : Type*} [Fintype A]
    (r p q : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (hp : ∀ a, 0 < r a → 0 < p a)
    (hq : ∀ a, 0 < r a → 0 < q a) :
    (∑ a, r a * supportLogRatio p q a) = finiteKL r p - finiteKL r q := by
  rw [finiteKL, finiteKL, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : r a = 0
  · simp [hz]
  have hra : 0 < r a := lt_of_le_of_ne (hr a) (Ne.symm hz)
  have hpa := hp a hra
  have hqa := hq a hra
  rw [supportLogRatio, ite_eq_left hpa, Real.log_div hqa.ne' hpa.ne',
    Real.log_div hz hpa.ne', Real.log_div hz hqa.ne']
  ring

/-- The arithmetic step from the two KL bounds in the numerator argument. -/
theorem sum_log_ratio_le_of_KL_separation {A : Type*} [Fintype A]
    (r p q : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (hp : ∀ a, 0 < r a → 0 < p a)
    (hq : ∀ a, 0 < r a → 0 < q a) {small separated : ℝ}
    (hsmall : finiteKL r p ≤ small) (hsep : separated ≤ finiteKL r q) :
    (∑ a, r a * supportLogRatio p q a) ≤ small - separated := by
  rw [sum_log_ratio_eq_KL_gap r p q hr hp hq]
  linarith

/-- Continuity in the empirical distribution against a fixed true law,
using only the real finite expression where the empirical support lies in
the true support. This does not assign a finite value to infinite KL. -/
theorem finiteKL_empirical_tendsto_zero {A : Type*} [Fintype A]
    (r : ℕ → A → ℝ) (p : A → ℝ)
    (h : ∀ a, Tendsto (fun n ↦ r n a) atTop (𝓝 (p a))) :
    Tendsto (fun n ↦ finiteKL (r n) p) atTop (𝓝 0) := by
  have hcoord (a : A) : Continuous (fun x : ℝ ↦ x * Real.log (x / p a)) := by
    by_cases ha : p a = 0
    · simp [ha, continuous_const]
    have heq : (fun x : ℝ ↦ x * Real.log (x / p a)) =
        fun x ↦ x * Real.log x - x * Real.log (p a) := by
      funext x
      by_cases hx : x = 0
      · simp [hx]
      · rw [Real.log_div hx ha, mul_sub]
    rw [heq]
    exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
  have hs (a : A) : p a * Real.log (p a / p a) = 0 := by
    by_cases hz : p a = 0
    · simp [hz]
    · simp [div_self hz]
  have hsum := tendsto_finsetSum (s := Finset.univ) fun a _ ↦
    ((hcoord a).continuousAt.tendsto.comp (h a))
  simpa only [Function.comp_def, finiteKL, hs, Finset.sum_const_zero] using hsum

#print axioms finiteKL_empirical_tendsto_zero
#print axioms sum_log_ratio_eq_KL_gap
#print axioms sum_log_ratio_le_of_KL_separation

end Foundation.PosteriorLikelihoodGap
