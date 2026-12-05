import Foundation.PosteriorPinskerGap

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory
open Foundation.Information Foundation.EmpiricalFrequencies
open Foundation.PosteriorPinskerGap Foundation.PosteriorObservedSupport

namespace Foundation.PosteriorActualNumerator

theorem frequency_pos_iff_observed {Ω A : Type*} [DecidableEq A]
    (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) {a : A} (hn : 0 < n) :
    0 < frequency X a n ω ↔ ∃ i ∈ Finset.range n, X i ω = a := by
  let term (i : ℕ) : ℝ := if X i ω = a then 1 else 0
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  change (0 < (∑ i ∈ Finset.range n, term i) / (n : ℝ)) ↔ _
  rw [lt_div_iff₀ hnr, zero_mul]
  constructor
  · intro hs
    by_contra h
    push Not at h
    have hz : (∑ i ∈ Finset.range n, term i) = 0 :=
      Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (h i hi))
    linarith
  · rintro ⟨i, hi, hea⟩
    have hsum := Finset.single_le_sum (f := term)
      (fun j _ ↦ by dsimp [term]; split <;> norm_num) hi
    have h1 : term i = 1 := ite_eq_left hea
    linarith

/-- A single almost-sure event gives one eventual sample-size bound, uniform
over all probability laws in the far set, including a candidate assigning
zero probability to an observed cell. This is the actual numerator
integrand, before integration against a prior. -/
theorem uniform_actual_numerator_ae {Ω : Type*} {A : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [DecidableEq A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {ε : ℝ} (he : 0 < ε) :
    let p : A → ℝ := fun a ↦ μ.real {w | X 0 w = a}
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ q : A → ℝ, IsLaw q →
      (ε ≤ ∑ a, |p a - q a|) →
      (∏ i ∈ Finset.range n, q (X i ω) / p (X i ω)) ≤
        Real.exp (-(ε^2 / 16) * (n : ℝ)) := by
  dsimp only
  let p : A → ℝ := fun a ↦ μ.real {w | X 0 w = a}
  change ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ q : A → ℝ, IsLaw q →
      (ε ≤ ∑ a, |p a - q a|) →
      (∏ i ∈ Finset.range n, q (X i ω) / p (X i ω)) ≤ _
  filter_upwards [frequencies_ae X hmeas hind hid, observations_in_support_ae X hid] with ω hfreq hobs
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have laws : ∀ᶠ n in atTop, IsLaw (fun a ↦ frequency X a n ω) :=
    hpos.mono fun n hn ↦ empirical_is_law X ω n hn
  have support : ∀ n a, 0 < frequency X a n ω → 0 < p a := by
    intro n a h
    by_cases hn : 0 < n
    · obtain ⟨i, _, hia⟩ := (frequency_pos_iff_observed X ω n hn).mp h
      simpa only [hia, p] using hobs i
    · have hn0 : n = 0 := by omega
      subst n
      simp [frequency] at h
  have hu := uniform_supported_numerator (fun n a ↦ frequency X a n ω)
    p laws support hfreq he
  filter_upwards [hu, hpos] with n hfar hn
  intro q hq hdist
  by_cases hs : ∀ i ∈ Finset.range n, 0 < q (X i ω)
  · have hqemp : ∀ a, 0 < frequency X a n ω → 0 < q a := by
      intro a ha
      obtain ⟨i, hi, hia⟩ := (frequency_pos_iff_observed X ω n hn).mp ha
      simpa only [hia] using hs i hi
    have hg := grouped_log_on_observed X ω n p q (fun i _ ↦ hobs i) hs
    have hb := hfar q hq hqemp hdist
    rw [← hg] at hb
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hbound := (div_le_iff₀ hnr).mp hb
    have hprod : 0 < ∏ i ∈ Finset.range n, q (X i ω) / p (X i ω) :=
      Finset.prod_pos fun i hi ↦ div_pos (hs i hi) (hobs i)
    simpa only [Real.exp_log hprod] using Real.exp_le_exp.mpr hbound
  · push Not at hs
    obtain ⟨i, hi, hqi⟩ := hs
    have hzero : q (X i ω) = 0 := le_antisymm hqi (hq.1 _)
    have hpzero : (∏ j ∈ Finset.range n, q (X j ω) / p (X j ω)) = 0 :=
      Finset.prod_eq_zero hi (by simp [hzero])
    rw [hpzero]
    exact (Real.exp_pos _).le

#print axioms frequency_pos_iff_observed
#print axioms uniform_actual_numerator_ae

end Foundation.PosteriorActualNumerator
