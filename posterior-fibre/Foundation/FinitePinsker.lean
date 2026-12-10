import Foundation.InformationCharacterization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Set
open scoped BigOperators
open Foundation.Information

namespace Foundation.FinitePinsker

private noncomputable def potential (x : ℝ) : ℝ :=
  x * Real.log x + (1-x) * Real.log (1-x) - 2*x^2

private noncomputable def slopePotential (x : ℝ) : ℝ :=
  Real.log x - Real.log (1-x) - 4*x

private theorem deriv_potential {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt potential (slopePotential x) x := by
  have hsub : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using
      (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have h := ((Real.hasDerivAt_mul_log hx.1.ne').add
    ((Real.hasDerivAt_mul_log (sub_pos.mpr hx.2).ne').comp x hsub)).sub
      (((hasDerivAt_id x).pow 2).const_mul 2)
  unfold potential slopePotential
  convert h using 1
  · funext y
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    ring

private theorem deriv_slope {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt slopePotential (1/x + 1/(1-x) - 4) x := by
  have hsub : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using
      (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have h := ((Real.hasDerivAt_log hx.1.ne').sub
    ((Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x hsub)).sub
      ((hasDerivAt_id x).const_mul 4)
  unfold slopePotential
  convert h using 1
  · funext y
    simp only [Pi.sub_apply, Function.comp_apply, id_eq]
  · ring

private theorem potential_convex : ConvexOn ℝ (Icc (0:ℝ) 1) potential := by
  have hcont : Continuous potential := by
    unfold potential
    fun_prop (disch := exact Real.continuous_mul_log)
  have hd : EqOn (deriv potential) slopePotential (Ioo (0:ℝ) 1) :=
    fun _ h => (deriv_potential h).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hcont.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (deriv_potential hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hh : DifferentiableOn ℝ slopePotential (Ioo (0:ℝ) 1) :=
      fun x hx => (deriv_slope hx).differentiableAt.differentiableWithinAt
    exact hh.congr hd
  · intro x hx
    rw [interior_Icc] at hx
    change 0 ≤ deriv (deriv potential) x
    have he : deriv potential =ᶠ[nhds x] slopePotential :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hd
    rw [he.deriv_eq, (deriv_slope hx).deriv]
    have hpos : 0 < x*(1-x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    have heq : 1/x + 1/(1-x) - 4 = (2*x-1)^2 / (x*(1-x)) := by
      field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
      ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) hpos.le

/-- Closed candidate interval and interior reference. The sharp natural-log
constant comes from the Bernoulli negative entropy curvature. -/
theorem binary_pinsker_formula (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    2 * (a-b)^2 ≤ a * (Real.log a - Real.log b) +
      (1-a) * (Real.log (1-a) - Real.log (1-b)) := by
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have hs : potential b + slopePotential b * (a-b) ≤ potential a := by
    rcases lt_trichotomy a b with h | h | h
    · have hv := potential_convex.slope_le_of_hasDerivAt ha hb' h (deriv_potential hb)
      rw [slope_def_field] at hv
      have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hv
      linarith
    · subst a
      simp
    · have hv := potential_convex.le_slope_of_hasDerivAt hb' ha h (deriv_potential hb)
      rw [slope_def_field] at hv
      have hh := (le_div_iff₀ (sub_pos.mpr h)).mp hv
      linarith
  unfold potential slopePotential at hs
  linarith

private theorem binary_pinsker {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hd : Dominated (binary a) (binary b)) :
    2 * (a-b)^2 ≤ kl (binary a) (binary b) := by
  by_cases h0 : b = 0
  · have hac : a = 0 := by
      by_contra h
      exact (hd true (by simpa [binary] using h)) (by simp [binary, h0])
    rw [h0, hac]
    simp [kl]
  by_cases h1 : b = 1
  · have hac : a = 1 := by
      by_contra h
      exact (hd false (by simpa only [binary, Bool.false_eq_true, ↓reduceIte] using
        (show (1:ℝ)-a ≠ 0 by intro e; apply h; linarith))) (by simp [binary, h1])
    rw [h1, hac]
    simp [kl]
  rw [kl_eq_log_difference hd]
  have hf := binary_pinsker_formula a b ha
    ⟨lt_of_le_of_ne hb.1 (Ne.symm h0), lt_of_le_of_ne hb.2 h1⟩
  simp [binary]
  nlinarith only [hf]

/-- Pinsker on a finite alphabet, including boundary candidate laws.
Outside the supported face the manuscript's extended divergence is infinite. -/
theorem finite_pinsker {ι : Type} [Fintype ι] {q p : ι → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p) :
    2 * ((∑ i, |q i - p i|) / 2)^2 ≤ kl q p := by
  classical
  let k : ι → Bool → ℝ := fun i => point (decide (p i < q i))
  have hk : ∀ i, IsLaw (k i) := fun i => point_law _
  let a := push q k true
  let b := push p k true
  have hl {f : Bool → ℝ} (hf : IsLaw f) : f = binary (f true) := by
    have hsum := hf.2
    simp only [Fintype.sum_bool] at hsum
    funext j
    cases j
    · simp only [binary, Bool.false_eq_true, ↓reduceIte]
      linarith
    · rfl
  have hI {f : Bool → ℝ} (hf : IsLaw f) : f true ∈ Icc (0:ℝ) 1 := by
    refine ⟨hf.1 true, ?_⟩
    have hsum := hf.2
    simp only [Fintype.sum_bool] at hsum
    linarith [hf.1 false]
  have hq' := push_law hq hk
  have hp' := push_law hp hk
  have hbin := binary_pinsker (hI hq') (hI hp') (by
    rw [← hl hq', ← hl hp']
    exact push_dom hp hk hs)
  rw [← hl hq', ← hl hp'] at hbin
  have hmass : (∑ i, |q i - p i|) = 2 * (a - b) := by
    have hid (i : ι) : |q i - p i| =
        2 * (q i * k i true - p i * k i true) - (q i - p i) := by
      by_cases hi : p i < q i
      · simp [k, point, hi, abs_of_pos (sub_pos.mpr hi)]
        ring
      · simp [k, point, hi, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hi))]
    simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [a, b, push]
    rw [hq.2, hp.2, Finset.sum_sub_distrib]
    ring
  rw [hmass]
  have hh : 2 * (a-b) / 2 = a-b := by ring
  rw [hh]
  exact hbin.trans (kl_data_processing hq hp hk hs)

#print axioms finite_pinsker
#print axioms binary_pinsker_formula

end Foundation.FinitePinsker
