import Foundation.MaxEnt

open scoped BigOperators
open Foundation.Information
namespace Foundation.BranchCostTilt

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]

/-- The free marginal pays the attained conditional cost as an exponential
penalty; this is an exact KL identity, with zero candidate masses allowed. -/
theorem marginal_identity {p q : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hq : IsLaw q) (d : ι → ℝ) :
    kl q p + (∑ i, q i * d i) =
      kl q (tilt p (fun i => -d i)) - Real.log (partition p (fun i => -d i)) := by
  let u : ι → ℝ := fun i => -d i
  have hlog (i : ι) : Real.log (tilt p u i) - Real.log (p i) =
      -d i - Real.log (partition p u) := by
    rw [tilt, Real.log_div (mul_ne_zero (hp i).ne' (Real.exp_ne_zero _))
      (partition_pos hp u).ne', Real.log_mul (hp i).ne' (Real.exp_ne_zero _),
      Real.log_exp]
    dsimp [u]
    ring
  change kl q p + (∑ i, q i * d i) = kl q (tilt p u) - Real.log (partition p u)
  rw [kl_three_point (fun i _ => (tilt_pos hp u i).ne') (fun i _ => (hp i).ne')]
  simp_rw [hlog, mul_sub, mul_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hq.2, one_mul]
  ring

/-- Unique optimized marginal whenever the prior is positive and costs are
finite. The costs need not be equal, nor even assumed nonnegative here. -/
theorem marginal_unique {p q : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hq : IsLaw q) (d : ι → ℝ) :
    let r := tilt p (fun i => -d i)
    kl r p + (∑ i, r i * d i) ≤ kl q p + (∑ i, q i * d i) ∧
    (kl r p + (∑ i, r i * d i) = kl q p + (∑ i, q i * d i) ↔ q = r) := by
  let u : ι → ℝ := fun i => -d i
  dsimp only
  have hr := tilt_law hp u
  have hs : Dominated q (tilt p u) := fun i _ => (tilt_pos hp u i).ne'
  have hz : kl (tilt p u) (tilt p u) = 0 :=
    (kl_eq_zero_iff hr hr (fun _ h => h)).mpr rfl
  rw [marginal_identity hp hr d, marginal_identity hp hq d, hz]
  refine ⟨by linarith [kl_nonneg hq hr hs], ?_⟩
  constructor
  · intro h
    exact (kl_eq_zero_iff hq hr hs).mp (by linarith)
  · rintro rfl
    rw [hz]

/-- Given rowwise attained minima, the exact joint cost gap is the marginal
KL gap plus the nonnegative weighted row regrets. -/
theorem joint_gap {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : IsLaw q)
    (s r best : ι → κ → ℝ) (hr : ∀ i, IsLaw (r i))
    (hb : ∀ i, IsLaw (best i))
    (hrs : ∀ i, q i ≠ 0 → Dominated (r i) (s i))
    (hbs : ∀ i, Dominated (best i) (s i)) :
    let d := fun i => kl (best i) (s i)
    let a := tilt p (fun i => -d i)
    kl (fun x : ι × κ => q x.1 * r x.1 x.2) (fun x => p x.1 * s x.1 x.2) -
    kl (fun x : ι × κ => a x.1 * best x.1 x.2) (fun x => p x.1 * s x.1 x.2) =
    kl q a + ∑ i, q i * (kl (r i) (s i) - d i) := by
  dsimp only
  let d := fun i => kl (best i) (s i)
  let a := tilt p (fun i => -d i)
  have ha := tilt_law hp (fun i => -d i)
  have hz : kl a a = 0 := (kl_eq_zero_iff ha ha (fun _ h => h)).mpr rfl
  change _ - kl (fun x : ι × κ => a x.1 * best x.1 x.2)
    (fun x => p x.1 * s x.1 x.2) = kl q a + ∑ i, q i * (kl (r i) (s i) - d i)
  rw [kl_chain q p r s hr (fun i _ => (hp i).ne') hrs,
      kl_chain a p best s hb (fun i _ => (hp i).ne') (fun i _ => hbs i)]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith only [marginal_identity hp hq d, marginal_identity hp ha d, hz]

/-- Every finite-cost competitor has no smaller joint KL. Equality pins
down the tilted marginal even if a row optimizer is not unique. -/
theorem joint_minimum {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : IsLaw q)
    (s r best : ι → κ → ℝ) (hr : ∀ i, IsLaw (r i))
    (hb : ∀ i, IsLaw (best i))
    (hrs : ∀ i, q i ≠ 0 → Dominated (r i) (s i))
    (hbs : ∀ i, Dominated (best i) (s i))
    (hbest : ∀ i, q i ≠ 0 → kl (best i) (s i) ≤ kl (r i) (s i)) :
    let a := tilt p (fun i => -kl (best i) (s i))
    let C := fun m (v : ι → κ → ℝ) =>
      kl (fun x : ι × κ => m x.1 * v x.1 x.2) (fun x => p x.1 * s x.1 x.2)
    C a best ≤ C q r ∧ (C a best = C q r → q = a) := by
  dsimp only
  let a := tilt p (fun i => -kl (best i) (s i))
  have ha : IsLaw a := tilt_law hp _
  have hd : Dominated q a := fun i _ => (tilt_pos hp _ i).ne'
  have hreg : 0 ≤ ∑ i, q i * (kl (r i) (s i) - kl (best i) (s i)) := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : q i = 0
    · simp [hi]
    · exact mul_nonneg (hq.1 i) (sub_nonneg.mpr (hbest i hi))
  have hg := joint_gap hp hq s r best hr hb hrs hbs
  dsimp only at hg
  have hn := kl_nonneg hq ha hd
  refine ⟨by linarith, ?_⟩
  intro h
  exact (kl_eq_zero_iff hq ha hd).mp (by linarith)

#print axioms marginal_identity
#print axioms marginal_unique
#print axioms joint_gap
#print axioms joint_minimum

end Foundation.BranchCostTilt
