import Foundation.Updating
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Sequential characterization of the closed-simplex envelope of positive-law KL. -/
noncomputable section
namespace Foundation.Information
open Filter
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι]

/-- A continuous affine lower bound in the two laws, indexed by a real test function. -/
def dualBound (q p u : ι → ℝ) : ℝ := ∑ i, q i * u i - ∑ i, p i * Real.exp (u i) + 1

theorem dualBound_le_kl {q p : ι → ℝ} (hq : IsLaw q) (hp : IsLaw p)
    (hs : Dominated q p) (u : ι → ℝ) : dualBound q p u ≤ kl q p := by
  have hcell (i : ι) : q i * u i - p i * Real.exp (u i) + q i ≤ q i * Real.log (q i / p i) := by
    by_cases h : q i = 0
    · simp [h, mul_nonneg (hp.1 i) (Real.exp_pos _).le]
    · let z := p i * Real.exp (u i)
      have hz : 0 < z := mul_pos (lt_of_le_of_ne (hp.1 i) (Ne.symm (hs i h))) (Real.exp_pos _)
      have hg := mul_nonneg hz.le (InformationTheory.klFun_nonneg (div_nonneg (hq.1 i) hz.le))
      rw [InformationTheory.klFun_apply, Real.log_div h hz.ne'] at hg
      have hzr : z * (q i / z) = q i := by field_simp
      simp only [mul_sub, mul_add, ← mul_assoc, hzr, mul_one] at hg
      dsimp [z] at hg
      rw [Real.log_mul (hs i h) (Real.exp_ne_zero _), Real.log_exp] at hg
      rw [Real.log_div h (hs i h)]
      linarith only [hg]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcell i
  simpa [dualBound, kl, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq.2] using hsum

/-- Every strict finite lower bound on the extended cost is already exceeded by
some continuous affine test. Includes the infinite-cost support boundary. -/
theorem exists_dualBound_gt {q p : ι → ℝ} (hq : IsLaw q) (hp : IsLaw p)
    {b : ℝ} (hb : (b : WithTop ℝ) < updateCost q p) : ∃ u, b < dualBound q p u := by
  classical
  by_cases hs : Dominated q p
  · rw [updateCost_finite hs, WithTop.coe_lt_coe] at hb
    let ε := (kl q p - b) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let u (i : ι) := if q i = 0 then Real.log ε else Real.log (q i / p i)
    have hlin (i : ι) : q i * u i = q i * Real.log (q i / p i) := by by_cases h : q i=0 <;> simp [u,h]
    have he (i : ι) : p i * Real.exp (u i) ≤ q i + ε * p i := by
      by_cases hi : q i = 0
      · simp [u,hi,Real.exp_log hε,mul_comm]
      · have hppos := lt_of_le_of_ne (hp.1 i) (Ne.symm (hs i hi))
        have hqpos := lt_of_le_of_ne (hq.1 i) (Ne.symm hi)
        simp only [u,hi,↓reduceIte,Real.exp_log (div_pos hqpos hppos)]
        rw [show p i * (q i / p i) = q i by field_simp]
        linarith [mul_nonneg hε.le (hp.1 i)]
    have he' := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_one] at he'
    refine ⟨u, ?_⟩
    simp only [dualBound,hlin,← kl.eq_def]
    dsimp [ε] at he'
    linarith
  · obtain ⟨j,hqj,hpj⟩ : ∃ j, q j ≠ 0 ∧ p j = 0 := by
      simpa [Dominated, not_forall] using hs
    let u (i : ι) := if i = j then (b+1) / q j else 0
    have he (i : ι) : p i * Real.exp (u i) = p i := by by_cases h : i=j <;> simp [u,h,hpj]
    refine ⟨u, ?_⟩
    simp only [dualBound, he, hp.2, sub_add_cancel]
    simp [u,mul_ite,hqj,mul_div_cancel₀]

/-- The lower bound along every positive interior approximation, including a
divergence to infinity when the target charges an unsupported atom. -/
theorem kl_envelope_liminf {q p : ι → ℝ} (hq : IsLaw q) (hp : IsLaw p)
    {Q P : ℕ → ι → ℝ} (hQ : ∀ n, IsLaw (Q n)) (hP : ∀ n, IsLaw (P n))
    (hdom : ∀ n, Dominated (Q n) (P n))
    (cq : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i)))
    (cp : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i)))
    (b : ℝ) (hb : (b : WithTop ℝ) < updateCost q p) :
    ∀ᶠ n in atTop, b < kl (Q n) (P n) := by
  obtain ⟨u, hu⟩ := exists_dualBound_gt hq hp hb
  have ht : Tendsto (fun n => dualBound (Q n) (P n) u) atTop (𝓝 (dualBound q p u)) :=
    ((tendsto_finsetSum _ fun i _ => (cq i).mul_const (u i)).sub
     (tendsto_finsetSum _ fun i _ => (cp i).mul_const (Real.exp (u i)))).add_const 1
  exact (ht.eventually (eventually_gt_nhds hu)).mono fun n h => h.trans_le
    (dualBound_le_kl (hQ n) (hP n) (hdom n) u)

/-- Add a common pseudocount at each atom and renormalize. -/
def smoothLaw (q : ι → ℝ) (a : ℝ) (i : ι) : ℝ :=
  (q i + a) / (1 + (Fintype.card ι : ℝ) * a)

theorem smoothLaw_pos {q : ι → ℝ} (hq : IsLaw q) {a : ℝ} (ha : 0 < a) (i : ι) :
    0 < smoothLaw q a i := by
  unfold smoothLaw
  exact div_pos (add_pos_of_nonneg_of_pos (hq.1 i) ha) (by positivity)

theorem smoothLaw_law {q : ι → ℝ} (hq : IsLaw q) {a : ℝ} (ha : 0 < a) :
    IsLaw (smoothLaw q a) := by
  refine ⟨fun i => (smoothLaw_pos hq ha i).le, ?_⟩
  simp only [smoothLaw, ← Finset.sum_div, Finset.sum_add_distrib, hq.2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact div_self (by positivity)

theorem smoothLaw_limit (q : ι → ℝ) (i : ι) :
    Tendsto (fun n : ℕ => smoothLaw q (1 / ((n:ℝ)+1)) i) atTop (𝓝 (q i)) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hn := ht.const_add (q i)
  have hd := (ht.const_mul (Fintype.card ι : ℝ)).const_add 1
  simpa [smoothLaw, Pi.div_def] using hn.div hd (by simp)

/-- Common smoothing is a positive-interior recovery sequence on every dominated face.
Both distributions receive the same pseudocount at atoms null under both laws. -/
theorem kl_envelope_recovery {q p : ι → ℝ} (_hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p) :
    Tendsto (fun n : ℕ => kl (smoothLaw q (1 / ((n:ℝ)+1))) (smoothLaw p (1 / ((n:ℝ)+1))))
      atTop (𝓝 (kl q p)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let Q n := smoothLaw q (ε n)
  let P n := smoothLaw p (ε n)
  have hs' (n : ℕ) : Dominated (Q n) (P n) := fun i _ => (smoothLaw_pos hp (he n) i).ne'
  change Tendsto (fun n => kl (Q n) (P n)) _ _
  simp_rw [kl_eq_log_difference (hs' _), kl_eq_log_difference hs]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases h : p i = 0
  · have hqi : q i = 0 := by_contra fun hn => hs i hn h
    have heq (n : ℕ) : Q n i = P n i := by simp [Q,P,smoothLaw,h,hqi]
    simp only [heq,hqi,h,zero_mul,sub_self]
    exact tendsto_const_nhds
  · have cq : Tendsto (fun n => Q n i) atTop (𝓝 (q i)) := smoothLaw_limit q i
    have cp : Tendsto (fun n => P n i) atTop (𝓝 (p i)) := smoothLaw_limit p i
    exact (Real.continuous_mul_log.continuousAt.tendsto.comp cq).sub
      (cq.mul ((Real.continuousAt_log h).tendsto.comp cp))

/-- Charging a reference-null atom forces divergence along *every* supported
approximating pair, including the common positive smoothing sequence. -/
theorem kl_envelope_infinite {q p : ι → ℝ} (hq : IsLaw q) (hp : IsLaw p) (hs : ¬ Dominated q p)
    {Q P : ℕ → ι → ℝ} (hQ : ∀ n, IsLaw (Q n)) (hP : ∀ n, IsLaw (P n))
    (hdom : ∀ n, Dominated (Q n) (P n))
    (cq : ∀ i, Tendsto (fun n => Q n i) atTop (𝓝 (q i)))
    (cp : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i))) :
    Tendsto (fun n => kl (Q n) (P n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  exact (kl_envelope_liminf hq hp hQ hP hdom cq cp b (by rw [updateCost_infinite hs]; exact WithTop.coe_lt_top _)).mono
    fun _ h => h.le

end Foundation.Information
