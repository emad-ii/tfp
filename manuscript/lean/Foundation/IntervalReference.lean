import Foundation.Probability
import Mathlib
/-! # Uniform measure on a bounded affine interval (§11.8)
The numerical bounds alone do not determine a measure. Congruence
invariance applies to subintervals of the same endpoint type, including
singletons. The latter matters because a half-open interval omits one end. -/
namespace Foundation.IntervalReference
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem interval_readings (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ} (hab : a < b)
    (hs : ν.real (Icc a b) = 1)
    (atoms : ∀ x ∈ Icc a b, ν.real {x} = ν.real {b})
    (congruent : ∀ x y u v : ℝ, a ≤ x → x ≤ y → y ≤ b → a ≤ u → u ≤ v → v ≤ b →
      y-x = v-u → ν.real (Ioc x y) = ν.real (Ioc u v)) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → ν.real (Icc x y) = (y-x)/(b-a) := by
  let g (t : ℝ) := a + (b-a)*t
  have hg : StrictMono g := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr hab)) _
  have hg0 : g 0 = a := by simp [g]
  have hg1 : g 1 = b := by simp [g]
  let f (t : ℝ) := ν.real (Ioc a (g t))
  have hmono : MonotoneOn f (Icc 0 1) := fun _ _ _ _ h => measureReal_mono (Ioc_subset_Ioc_right (hg.monotone h))
  have hadd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) : f (x+y) = f x + f y := by
    have ha : a ≤ g x := hg0 ▸ hg.monotone hx
    have hab' : g x ≤ g (x+y) := hg.monotone (by linarith)
    have hc : g (x+y) ≤ b := hg1 ▸ hg.monotone hxy
    have he := congruent (g x) (g (x+y)) a (g y) ha hab' hc le_rfl
      (hg0 ▸ hg.monotone hy) (hg1 ▸ hg.monotone (by linarith)) (by dsimp [g]; ring)
    change ν.real (Ioc a (g (x+y))) = _
    rw [← Ioc_union_Ioc_eq_Ioc ha hab', measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, he]
  have hlin := fun t ht => Foundation.Probability.unit_cauchy hmono hadd (x := t) ht
  have hhalf (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      ν.real (Ioc x y) = f 1 * ((y-x)/(b-a)) := by
    let t := (y-x)/(b-a)
    have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hab.le)
    have h1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).2 (by linarith)
    have hgt : g t = a+(y-x) := by dsimp [g,t]; field_simp [sub_ne_zero.mpr hab.ne']
    exact (congruent x y a (g t) hx hxy hy le_rfl (hg0 ▸ hg.monotone h0)
      (hg1 ▸ hg.monotone h1) (by rw [hgt]; ring)).trans (hlin t ⟨h0,h1⟩)
  have hb0 : ν.real {b} = 0 := by
    by_contra! hn
    have hp : 0 < ν.real {b} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    let e := ν.real {b} / 2
    have he : 0 < e := half_pos hp
    have he1 : e ≤ 1 := by dsimp [e]; linarith [measureReal_le_one (μ := ν) (s := {b})]
    let u := g (1-e)
    have hU : a ≤ u := hg0 ▸ hg.monotone (by linarith)
    have hu : u < b := hg1 ▸ hg (by linarith)
    have hb := measureReal_mono (μ := ν) (singleton_subset_iff.mpr (show b ∈ Ioc u b from ⟨hu,le_rfl⟩))
    rw [hhalf u b hU hu.le le_rfl] at hb
    have heq : (b-u)/(b-a) = e := by dsimp [u,g]; field_simp [sub_ne_zero.mpr hab.ne']; ring
    rw [heq] at hb
    have hf : f 1 ≤ 1 := measureReal_le_one
    have := hb.trans (mul_le_of_le_one_left he.le hf)
    dsimp [e] at this
    linarith
  have hclosed (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      ν.real (Icc x y) = ν.real (Ioc x y) := by
    have hU : Icc x y = {x} ∪ Ioc x y := by ext z; simp; grind
    rw [hU, measureReal_union (by simp) measurableSet_Ioc,
      atoms x ⟨hx,hxy.trans hy⟩, hb0, zero_add]
  have hf : f 1 = 1 := by
    change ν.real (Ioc a (g 1)) = 1
    rw [hg1, ← hclosed a b le_rfl hab.le le_rfl, hs]
  intro x y hx hxy hy
  rw [hclosed x y hx hxy hy, hhalf x y hx hxy hy, hf, one_mul]

/-- Equality of the Borel measures themselves, including both interval endpoints. -/
theorem unique_affine_reference (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ}
    (hab : a < b) (hs : ν (Icc a b) = 1)
    (atoms : ∀ x ∈ Icc a b, ν.real {x} = ν.real {b})
    (congruent : ∀ x y u v : ℝ, a ≤ x → x ≤ y → y ≤ b → a ≤ u → u ≤ v → v ≤ b →
      y-x = v-u → ν.real (Ioc x y) = ν.real (Ioc u v)) :
    ν = ENNReal.ofReal (1/(b-a)) • (volume : Measure ℝ).restrict (Icc a b) := by
  have hread := interval_readings ν hab (by simp [Measure.real,hs]) atoms congruent
  have ha : (Icc a b) ∈ ae ν := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hs
  have hr : ν.restrict (Icc a b) = ν := Measure.restrict_eq_self_of_ae_mem ha
  apply Measure.ext_of_Icc
  intro u v _
  calc
    ν (Icc u v) = (ν.restrict (Icc a b)) (Icc u v) := by rw [hr]
    _ = _ := by
      rw [Measure.restrict_apply measurableSet_Icc, Measure.smul_apply,
        Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
      by_cases h : max u a ≤ min v b
      · have h' := hread (max u a) (min v b) (le_max_right u a) h (min_le_right v b)
        rw [← ofReal_measureReal (μ := ν), h', Real.volume_Icc,
          show (min v b - max u a) / (b-a) = (1/(b-a)) * (min v b - max u a) by ring,
          ENNReal.ofReal_mul (by positivity)]
        rfl
      · have he : Icc (u ⊔ a) (v ⊓ b) = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge h)
        simp [he]

#print axioms unique_affine_reference
#print axioms interval_readings
end
end Foundation.IntervalReference
