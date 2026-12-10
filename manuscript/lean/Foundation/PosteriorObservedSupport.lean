import Foundation.PosteriorLikelihoodIdentity

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators

namespace Foundation.PosteriorObservedSupport

/-- Every actual observation lies in the positive support of the
one-observation law on a single full-measure event. This uses only identical
marginals and countability, not independence or a full-support assumption. -/
theorem observations_in_support_ae {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → A)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ i, 0 < μ.real {w | X 0 w = X i ω} := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ ω ∂μ, ∀ a : A, X i ω = a → 0 < μ.real {w | X 0 w = a} := by
    rw [ae_all_iff]
    intro a
    by_cases ha : 0 < μ.real {w | X 0 w = a}
    · exact Filter.Eventually.of_forall fun _ _ ↦ ha
    have hzero : μ {w | X 0 w = a} = 0 :=
      (measureReal_eq_zero_iff).mp (le_antisymm (le_of_not_gt ha) measureReal_nonneg)
    have hzero' : μ {w | X i w = a} = 0 := by
      have heq := (hid i).measure_mem_eq (measurableSet_singleton a)
      simp only [preimage, mem_singleton_iff] at heq
      exact heq.trans hzero
    have hne : ∀ᵐ ω ∂μ, X i ω ≠ a := by
      rw [ae_iff]
      simpa only [not_ne_iff] using hzero'
    exact hne.mono fun _ hn heq ↦ (hn heq).elim
  exact h.mono fun ω hω ↦ hω (X i ω) rfl

/-- The supported grouped log identity holds simultaneously for every
sample size and every candidate positive on the true support. -/
theorem normalized_log_likelihood_ae {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → A)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ n (q : A → ℝ),
      (∀ a, 0 < μ.real {w | X 0 w = a} → 0 < q a) →
      Real.log (∏ i ∈ Finset.range n, q (X i ω) / μ.real {w | X 0 w = X i ω}) / n =
        ∑ a, Foundation.EmpiricalFrequencies.frequency X a n ω *
          Foundation.PosteriorKLSupport.supportLogRatio (fun a ↦ μ.real {w | X 0 w = a}) q a := by
  filter_upwards [observations_in_support_ae X hid] with ω hω
  intro n q hq
  exact Foundation.PosteriorLikelihoodIdentity.normalized_log_likelihood
    X ω n (fun a ↦ μ.real {w | X 0 w = a}) q (fun i _ ↦ hω i) hq

#print axioms observations_in_support_ae
#print axioms normalized_log_likelihood_ae

end Foundation.PosteriorObservedSupport
