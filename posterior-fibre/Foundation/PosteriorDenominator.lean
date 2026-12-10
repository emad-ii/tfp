import Foundation.PosteriorActualNumerator
import Foundation.PosteriorFiniteLikelihood

open MeasureTheory Filter ProbabilityTheory
open scoped ProbabilityTheory Topology BigOperators
open Foundation.Information Foundation.EmpiricalFrequencies Foundation.PosteriorKLSupport
open Foundation.PosteriorObservedSupport Foundation.PosteriorPinskerGap

namespace Foundation.PosteriorDenominator

/-- The same supported finite-KL neighbourhood gives one eventual lower
likelihood bound simultaneously for every candidate on an actual finite law. -/
theorem uniform_actual_lower_ae {Ω : Type*} {A : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [DecidableEq A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {ε : ℝ} (he : 0 < ε) :
    let p : A → ℝ := fun a ↦ μ.real {w | X 0 w = a}
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ q : A → ℝ, IsLaw q →
      (∀ a, 0 < p a → 0 < q a) → finiteKL p q ≤ ε →
      Real.exp (-(2*ε) * (n : ℝ)) ≤
        ∏ i ∈ Finset.range n, q (X i ω) / p (X i ω) := by
  dsimp only
  let p : A → ℝ := fun a ↦ μ.real {w | X 0 w = a}
  change ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ q : A → ℝ, IsLaw q →
      (∀ a, 0 < p a → 0 < q a) → finiteKL p q ≤ ε →
      Real.exp (-(2*ε) * (n : ℝ)) ≤ _
  have hp (a : A) : 0 ≤ p a := measureReal_nonneg
  obtain ⟨M,hM,hlog⟩ := uniform_KL_ball_log_ratio p ε hp
  filter_upwards [frequencies_ae X hmeas hind hid, observations_in_support_ae X hid] with ω hfreq hobs
  have hdiff : Tendsto (fun n ↦ ∑ a, |frequency X a n ω - p a|) atTop (𝓝 0) := by
    have hterm (a : A) : Tendsto (fun n ↦ |frequency X a n ω - p a|) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ p a) atTop (𝓝 (p a)) := tendsto_const_nhds
      have ha : Tendsto (fun n ↦ frequency X a n ω) atTop (𝓝 (p a)) := hfreq a
      simpa only [sub_self, abs_zero] using ((ha.sub hc).abs)
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum (s := Finset.univ) fun a _ ↦ hterm a)
  have hclose : ∀ᶠ n in atTop, (∑ a, |frequency X a n ω - p a|) * M < ε := by
    have ht := hdiff.mul (show Tendsto (fun _ : ℕ ↦ M) atTop (𝓝 M) from tendsto_const_nhds)
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds he)
  filter_upwards [hclose, eventually_gt_atTop (0 : ℕ)] with n hclose hn
  intro q hq hs hkl
  have hqbound (i : A) : q i ≤ 1 := by
    rw [← hq.2]
    exact Finset.single_le_sum (f := q) (fun j _ ↦ hq.1 j) (Finset.mem_univ i)
  have hunif := hlog q (fun i ↦ ⟨hq.1 i,hqbound i⟩) hs hkl
  have herr := Foundation.PosteriorFiniteLikelihood.weighted_log_error_le
    (fun a ↦ frequency X a n ω) p (supportLogRatio p q) M hunif
  have hself : finiteKL p p = 0 := by
    unfold finiteKL
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : p a = 0
    · simp [ha]
    · simp [div_self ha]
  have hmean := Foundation.PosteriorLikelihoodGap.sum_log_ratio_eq_KL_gap p p q hp
    (fun _ h ↦ h) hs
  rw [hself, zero_sub] at hmean
  have hr := (abs_le.mp herr).1
  rw [hmean] at hr
  have hg := grouped_log_on_observed X ω n p q (fun i _ ↦ hobs i) (fun i _ ↦ hs _ (hobs i))
  have hbound : -(2*ε) ≤ Real.log (∏ i ∈ Finset.range n, q (X i ω) / p (X i ω)) / n := by
    rw [hg]
    linarith
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnlog := (le_div_iff₀ hnr).mp hbound
  have hprod : 0 < ∏ i ∈ Finset.range n, q (X i ω) / p (X i ω) :=
    Finset.prod_pos fun i _ ↦ div_pos (hs _ (hobs i)) (hobs i)
  simpa only [Real.exp_log hprod] using Real.exp_le_exp.mpr hnlog

#print axioms uniform_actual_lower_ae

end Foundation.PosteriorDenominator
