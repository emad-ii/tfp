import Foundation.Entropy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Filter
open scoped Topology BigOperators

namespace Foundation.Information

variable {ι : Type*} [Fintype ι]

def fish (p u v : ι → ℝ) : ℝ := ∑ i, u i * v i / p i

private theorem log_line (p u : ℝ) (hp : p ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (p + t * u)) (p⁻¹ * u) 0 := by
  have ha : HasDerivAt (fun t : ℝ => p + t * u) u 0 :=
    by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add p
  have hb : HasDerivAt Real.log p⁻¹ (p + 0 * u) := by
    simpa using Real.hasDerivAt_log hp
  exact hb.comp 0 ha

/-- The symmetrized KL contrast determines the quadratic form on a positive
finite reference. For probability curves, the directions are zero-sum. -/
theorem symm_kl_tendsto_fish (p u v : ι → ℝ) (hp : ∀ i, 0 < p i) :
    Tendsto (fun t : ℝ =>
      (kl (fun i => p i + t * u i) (fun i => p i + t * v i) +
       kl (fun i => p i + t * v i) (fun i => p i + t * u i)) / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (fish p (u-v) (u-v))) := by
  have hlog (i : ι) := (log_line (p i) (u i) (hp i).ne').sub
    (log_line (p i) (v i) (hp i).ne')
  have hterm (i : ι) :
      Tendsto (fun t : ℝ => (u i-v i) *
        (t⁻¹ * (Real.log (p i + t*u i) - Real.log (p i + t*v i))))
      (𝓝[≠] (0:ℝ)) (𝓝 ((u i-v i) * (u i-v i) / p i)) := by
    have hs : Tendsto (fun t : ℝ => t⁻¹ *
        (Real.log (p i + t*u i) - Real.log (p i + t*v i)))
        (𝓝[≠] (0:ℝ)) (𝓝 ((p i)⁻¹*u i - (p i)⁻¹*v i)) := by
      simpa [Pi.sub_apply, smul_eq_mul] using (hlog i).tendsto_slope_zero
    have hc : Tendsto (fun _ : ℝ => u i-v i) (𝓝[≠] (0:ℝ)) (𝓝 (u i-v i)) :=
      tendsto_const_nhds
    have he : (u i-v i) * ((p i)⁻¹*u i - (p i)⁻¹*v i) =
        (u i-v i) * (u i-v i) / p i := by ring
    simpa only [he] using hc.mul hs
  have hn (a : ι → ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ i, 0 < p i + t * a i := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun t : ℝ => p i + t * a i) 0 := by fun_prop
    exact (hc.tendsto.eventually (eventually_gt_nhds (by simpa using hp i))).filter_mono nhdsWithin_le_nhds
  have hz : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  unfold fish
  change Tendsto _ _ (𝓝 (∑ i, (u i-v i) * (u i-v i) / p i))
  apply (tendsto_finsetSum Finset.univ (fun i _ => hterm i)).congr'
  filter_upwards [hn u, hn v, hz] with t hu hv ht
  simp only [kl, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hu i).ne' (hv i).ne', Real.log_div (hv i).ne' (hu i).ne']
  field_simp [ht]
  ring

theorem fish_polarization (p u v : ι → ℝ) :
    (fish p (u+v) (u+v) - fish p (u-v) (u-v)) / 4 = fish p u v := by
  unfold fish
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply, div_eq_mul_inv]
  ring

theorem fish_positive (p u : ι → ℝ) (hp : ∀ i, 0 < p i) (hu : u ≠ 0) :
    0 < fish p u u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  apply Finset.sum_pos' (fun j _ => div_nonneg (mul_self_nonneg _) (hp j).le)
  refine ⟨i, Finset.mem_univ i, ?_⟩
  exact div_pos (mul_self_pos.mpr hi) (hp i)

def rootLaw (p : ι → ℝ) (i : ι) : ℝ := 2 * Real.sqrt (p i)

def rootDirection (p u : ι → ℝ) (i : ι) : ℝ := u i / Real.sqrt (p i)

theorem rootLaw_radius (p : ι → ℝ) (hp : IsLaw p) :
    (∑ i, rootLaw p i ^ 2) = 4 := by
  have h (i : ι) : rootLaw p i ^ 2 = 4 * p i := by
    rw [rootLaw, mul_pow, Real.sq_sqrt (hp.1 i)]
    norm_num
  simp_rw [h]
  rw [← Finset.mul_sum, hp.2, mul_one]

omit [Fintype ι] in
theorem rootLaw_derivative (p u : ι → ℝ) (i : ι) (hp : 0 < p i) :
    HasDerivAt (fun t : ℝ => rootLaw (fun j => p j + t*u j) i)
      (rootDirection p u i) 0 := by
  have ha : HasDerivAt (fun t : ℝ => p i + t*u i) (u i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (u i)).const_add (p i)
  have hb : HasDerivAt Real.sqrt (1/(2*Real.sqrt (p i))) (p i + 0*u i) := by
    simpa using Real.hasDerivAt_sqrt hp.ne'
  convert (hb.comp 0 ha).const_mul 2 using 1
  · rfl
  · unfold rootDirection
    have hn := (Real.sqrt_pos.2 hp).ne'
    field_simp

theorem rootLaw_pullback (p u v : ι → ℝ) (hp : ∀ i, 0 < p i) :
    (∑ i, rootDirection p u i * rootDirection p v i) = fish p u v := by
  unfold fish rootDirection
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (hp i).le]

theorem rootLaw_tangent (p u : ι → ℝ) (hp : ∀ i, 0 < p i) (hu : ∑ i, u i = 0) :
    (∑ i, rootLaw p i * rootDirection p u i) = 0 := by
  have h (i : ι) : rootLaw p i * rootDirection p u i = 2*u i := by
    unfold rootLaw rootDirection
    field_simp [(Real.sqrt_pos.2 (hp i)).ne']
  simp_rw [h]
  rw [← Finset.mul_sum, hu, mul_zero]

/-- Equatorial reflection orthogonal to the permutation-fixed vector of ones. -/
def countingReflect (x : ι → ℝ) (i : ι) : ℝ :=
  x i - 2 * (∑ j, x j) / (Fintype.card ι : ℝ)

theorem countingReflect_sum [Nonempty ι] (x : ι → ℝ) :
    ∑ i, countingReflect x i = -(∑ i, x i) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [countingReflect, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem countingReflect_involutive [Nonempty ι] (x : ι → ℝ) :
    countingReflect (countingReflect x) = x := by
  funext i
  change countingReflect x i - 2 * (∑ j, countingReflect x j) / (Fintype.card ι : ℝ) = x i
  rw [countingReflect_sum]
  unfold countingReflect
  ring

theorem countingReflect_dot [Nonempty ι] (x y : ι → ℝ) :
    (∑ i, countingReflect x i * countingReflect y i) = ∑ i, x i * y i := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let n := (Fintype.card ι : ℝ)
  let a := 2 * (∑ j, x j) / n
  let b := 2 * (∑ j, y j) / n
  change (∑ i, (x i-a)*(y i-b)) = _
  have expand (i : ι) : (x i-a)*(y i-b) = x i*y i-(x i*b+a*y i)+a*b := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp [a,b,n]
  field_simp
  ring

theorem countingReflect_fixed [Nonempty ι] (x : ι → ℝ) :
    countingReflect x = x ↔ ∑ i, x i = 0 := by
  constructor
  · intro h
    have hh := countingReflect_sum x
    rw [h] at hh
    linarith
  · intro hx
    funext i
    simp [countingReflect, hx]

omit [Fintype ι] in
theorem relabel_fixed_constant [Nonempty ι] (x : ι → ℝ)
    (fixed : ∀ (e : ι ≃ ι) (i : ι), x (e i) = x i) :
    ∃ c : ℝ, ∀ i : ι, x i = c := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨x j, fun i => ?_⟩
  simpa using (fixed (Equiv.swap j i) j)

#print axioms relabel_fixed_constant
#print axioms countingReflect_involutive
omit [Fintype ι] in
theorem rootLaw_point [DecidableEq ι] (i j : ι) :
    rootLaw (fun k => if i = k then 1 else 0) j = (if i = j then 2 else 0) := by
  by_cases h : i = j <;> simp [rootLaw, h]

theorem rootLaw_uniform_constant (i : ι) :
    rootLaw (uniform ι) i = 2 * Real.sqrt (Fintype.card ι : ℝ)⁻¹ := rfl

#print axioms rootLaw_point
#print axioms rootLaw_uniform_constant
#print axioms countingReflect_dot
#print axioms countingReflect_fixed
#print axioms symm_kl_tendsto_fish
#print axioms fish_polarization
#print axioms fish_positive
#print axioms rootLaw_radius
#print axioms rootLaw_derivative
#print axioms rootLaw_pullback
#print axioms rootLaw_tangent

end Foundation.Information
