import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic

/-! Finite probability coordinates and relative entropy on its finite-valued domain. -/

noncomputable section
open scoped BigOperators

namespace Foundation.Information

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Nonnegative normalized weights on a specified finite space. -/
def IsLaw (q : ι → ℝ) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

/-- Every coordinate with positive mass in the final law has reference support. -/
def Dominated (q p : ι → ℝ) : Prop := ∀ i, q i ≠ 0 → p i ≠ 0

/-- Real-valued KL formula. Interpret as a divergence only on dominated laws.
The extended divergence is infinite off this domain. -/
def kl (q p : ι → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

variable {q p : ι → ℝ}

/-- The coordinate correction has zero total mass when both laws are normalized. -/
theorem kl_eq_sum_klFun (hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p) :
    kl q p = ∑ i, p i * InformationTheory.klFun (q i / p i) := by
  have hterm (i : ι) : p i * InformationTheory.klFun (q i / p i) =
      q i * Real.log (q i / p i) + p i - q i := by
    by_cases hi : p i = 0
    · have hqi : q i = 0 := by_contra fun hn => (hs i hn) hi
      simp [hi, hqi]
    · rw [InformationTheory.klFun_apply]
      field_simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq.2, hp.2, add_sub_cancel_right, kl]

theorem kl_nonneg (hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p) : 0 ≤ kl q p := by
  rw [kl_eq_sum_klFun hq hp hs]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i)
    (InformationTheory.klFun_nonneg (div_nonneg (hq.1 i) (hp.1 i)))

@[simp] theorem kl_self (p : ι → ℝ) : kl p p = 0 := by
  unfold kl
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : p i = 0 <;> simp [h]

theorem kl_eq_zero_iff (hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p) :
    kl q p = 0 ↔ q = p := by
  constructor
  · rw [kl_eq_sum_klFun hq hp hs]
    intro hsum
    funext i
    have hn (i : ι) := InformationTheory.klFun_nonneg (div_nonneg (hq.1 i) (hp.1 i))
    have hz := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun j => mul_nonneg (hp.1 j) (hn j)).mp hsum) i
    by_cases hi : p i = 0
    · by_contra hne
      exact hs i (hi ▸ hne) hi
    · have hone := (InformationTheory.klFun_eq_zero_iff (div_nonneg (hq.1 i) (hp.1 i))).mp
          ((mul_eq_zero.mp hz).resolve_left hi)
      simpa using (div_eq_iff hi).mp hone
  · rintro rfl
    exact kl_self _

/-- The algebraic decomposition works with zero final masses whenever support is respected. -/
theorem kl_eq_log_difference (hs : Dominated q p) :
    kl q p = ∑ i, (q i * Real.log (q i) - q i * Real.log (p i)) := by
  unfold kl
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : q i = 0
  · simp [hi]
  · rw [Real.log_div hi (hs i hi), mul_sub]

/-- The zero-weight row contributes nothing, so its conditional law is immaterial. -/
theorem kl_chain (q p : ι → ℝ) (r s : ι → κ → ℝ)
    (hr : ∀ i, IsLaw (r i)) (hp : Dominated q p)
    (hrs : ∀ i, q i ≠ 0 → Dominated (r i) (s i)) :
    kl (fun a : ι × κ => q a.1 * r a.1 a.2)
       (fun a : ι × κ => p a.1 * s a.1 a.2) =
      kl q p + ∑ i, q i * kl (r i) (s i) := by
  unfold kl
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : q i = 0
  · simp [hi]
  · have hterm (j : κ) : q i * r i j * Real.log (q i * r i j / (p i * s i j)) =
        r i j * (q i * Real.log (q i / p i)) + q i * (r i j * Real.log (r i j / s i j)) := by
      by_cases hj : r i j = 0
      · simp [hj]
      · rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hi (hp i hi))
          (div_ne_zero hj (hrs i hi j hj))]
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (hr i).2, one_mul]

/-- Reindexing both lists along a bijection preserves their divergence. -/
theorem kl_relabel (e : κ ≃ ι) (q p : ι → ℝ) :
    kl (q ∘ e) (p ∘ e) = kl q p := e.sum_comp (fun i => q i * Real.log (q i / p i))

/-- Shannon entropy uses natural logarithms and the finite-coordinate convention at zero. -/
def entropy (q : ι → ℝ) : ℝ := -(∑ i, q i * Real.log (q i))

/-- The normalized counting measure on the explicitly specified atom space. -/
def uniform (ι : Type*) [Fintype ι] : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

theorem uniform_isLaw [Nonempty ι] : IsLaw (uniform ι) := by
  constructor
  · intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp [uniform, Fintype.card_ne_zero]

theorem kl_uniform [Nonempty ι] (hq : IsLaw q) :
    kl q (uniform ι) = Real.log (Fintype.card ι) - entropy q := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [kl_eq_log_difference (q := q) (p := uniform ι) (fun _ _ => inv_ne_zero hc), Finset.sum_sub_distrib]
  simp_rw [uniform, Real.log_inv]
  rw [← Finset.sum_mul, hq.2]
  simp [entropy, sub_eq_add_neg, add_comm]

/-- Full equality of optimizer predicates for every feasible set of probability laws. -/
theorem counting_min_iff_max [Nonempty ι] (C : Set (ι → ℝ)) (hC : ∀ x ∈ C, IsLaw x)
    {x : ι → ℝ} (hx : x ∈ C) :
    (∀ y ∈ C, kl x (uniform ι) ≤ kl y (uniform ι)) ↔
    (∀ y ∈ C, entropy y ≤ entropy x) := by
  simp_rw [kl_uniform (hC x hx)]
  constructor
  · intro h y hy
    have hh := h y hy
    rwa [kl_uniform (hC y hy), sub_le_sub_iff_left] at hh
  · intro h y hy
    rw [kl_uniform (hC y hy), sub_le_sub_iff_left]
    exact h y hy

/-- Positive rescaling shifts every feasible score by a common constant. -/
theorem kl_scale_reference (hq : IsLaw q) (hs : Dominated q p) {c : ℝ} (hc : 0 < c) :
    kl q (fun i => c * p i) = kl q p - Real.log c := by
  have hterm (i : ι) : q i * Real.log (q i / (c * p i)) =
      q i * Real.log (q i / p i) - q i * Real.log c := by
    by_cases hi : q i = 0
    · simp [hi]
    · rw [Real.log_div hi (mul_ne_zero hc.ne' (hs i hi)), Real.log_mul hc.ne' (hs i hi),
          Real.log_div hi (hs i hi)]
      ring
  unfold kl
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]

end Foundation.Information
