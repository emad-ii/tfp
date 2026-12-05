import Mathlib

open scoped BigOperators

namespace Foundation.PosteriorFiniteLikelihood

/-- Finite-alphabet bound uniform over the candidate, provided its
log-likelihood ratio is uniformly bounded on the true support. -/
theorem weighted_log_error_le {ι : Type*} [Fintype ι]
    (empirical truth logRatio : ι → ℝ) (M : ℝ)
    (hM : ∀ i, |logRatio i| ≤ M) :
    |(∑ i, empirical i * logRatio i) - ∑ i, truth i * logRatio i| ≤
      (∑ i, |empirical i - truth i|) * M := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [← sub_mul]
  calc
    |∑ i, (empirical i - truth i) * logRatio i| ≤
      ∑ i, |(empirical i - truth i) * logRatio i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |empirical i - truth i| * M := by
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)

/-- A candidate assigning zero likelihood to any observed event has
zero finite-sample likelihood, without introducing a logarithm at zero. -/
theorem likelihood_zero_of_observed_zero {Ω : Type*} {n : ℕ}
    (sample : Fin n → Ω) (candidate : Ω → ℝ)
    (i : Fin n) (hi : candidate (sample i) = 0) :
    (∏ j, candidate (sample j)) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

#print axioms weighted_log_error_le
#print axioms likelihood_zero_of_observed_zero

end Foundation.PosteriorFiniteLikelihood
