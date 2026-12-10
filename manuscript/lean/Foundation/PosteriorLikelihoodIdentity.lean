import Foundation.EmpiricalFrequencies
import Foundation.PosteriorKLSupport

namespace Foundation.PosteriorLikelihoodIdentity
open scoped BigOperators
open Foundation.EmpiricalFrequencies Foundation.PosteriorKLSupport

/-- Group any finite sum of symbol contributions by its actual empirical
frequencies. This has no probability or log assumptions. -/
theorem frequency_grouping {Ω A : Type*} [Fintype A] [DecidableEq A]
    (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) (f : A → ℝ) :
    (∑ i ∈ Finset.range n, f (X i ω)) / n =
      ∑ a, frequency X a n ω * f a := by
  simp only [frequency, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  symm
  rw [Finset.sum_eq_single (X i ω)]
  · simp
  · intro a _ hne
    simp [Ne.symm hne]
  · simp

/-- Manuscript §17.2 grouped likelihood identity on its supported
positive branch. Its conclusion uses physical observations, not latent
state weights; the zero-likelihood case is proved separately. -/
theorem normalized_log_likelihood {Ω A : Type*} [Fintype A] [DecidableEq A]
    (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) (p q : A → ℝ)
    (hseen : ∀ i ∈ Finset.range n, 0 < p (X i ω))
    (hq : ∀ a, 0 < p a → 0 < q a) :
    Real.log (∏ i ∈ Finset.range n, q (X i ω) / p (X i ω)) / n =
      ∑ a, frequency X a n ω * supportLogRatio p q a := by
  rw [Real.log_prod (fun i hi ↦ (div_pos (hq _ (hseen i hi)) (hseen i hi)).ne')]
  rw [← frequency_grouping]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [supportLogRatio, hseen i hi]

#print axioms frequency_grouping
#print axioms normalized_log_likelihood
end Foundation.PosteriorLikelihoodIdentity
