import Foundation.MaxEnt
import Foundation.Updating

open scoped BigOperators Matrix

namespace Foundation.EpistemologyAudit

/-- An attained complexity constraint at the minimum forces zero probability
on every strictly more complex hypothesis. -/
theorem complexity_boundary_support {ι : Type*} [Fintype ι]
    (q K : ι → ℝ) (m : ℝ) (hq : ∀ i, 0 ≤ q i)
    (hK : ∀ i, m ≤ K i)
    (hcap : (∑ i, q i * (K i - m)) ≤ 0)
    (i : ι) (hi : m < K i) : q i = 0 := by
  have hterm : q i * (K i - m) ≤ ∑ j, q j * (K j - m) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hq j) (sub_nonneg.mpr (hK j)))
      (Finset.mem_univ i)
  have hzero : q i * (K i - m) = 0 :=
    le_antisymm (hterm.trans hcap) (mul_nonneg (hq i) (sub_nonneg.mpr (hK i)))
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hi.ne')

/-- Even a simple attained two-state completion need not be a finite tilt. -/
theorem no_finite_tilt_at_boundary (lam Z : ℝ) (hZ : 0 < Z) :
    Real.exp (-lam) / Z ≠ 0 := ne_of_gt (div_pos (Real.exp_pos _) hZ)

/-- Two prior features can each have a compatible witness, but not jointly.
Coordinates 0 and 1 of a uniform prior are both 1/3. -/
theorem individually_not_jointly_preservable :
    (∃ (q : Fin 3 → ℚ), (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      q 0 - q 1 = 1/3 ∧ q 0 = 1/3) ∧
    (∃ (q : Fin 3 → ℚ), (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      q 0 - q 1 = 1/3 ∧ q 1 = 1/3) ∧
    ¬ (∃ (q : Fin 3 → ℚ), q 0 - q 1 = 1/3 ∧ q 0 = 1/3 ∧ q 1 = 1/3) := by
  constructor
  · refine ⟨![1/3, 0, 2/3], ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Fin.sum_univ_succ]
    intro i
    fin_cases i <;> norm_num
  constructor
  · refine ⟨![2/3, 1/3, 0], ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Fin.sum_univ_succ]
    intro i
    fin_cases i <;> norm_num
  · rintro ⟨q, hd, h0, h1⟩
    linarith

/-- A zero-prior coordinate excludes every strictly positive feasible state. -/
theorem no_positive_candidate_on_zero_face {ι : Type*} (q p : ι → ℝ)
    (i : ι) (hp : p i = 0) (hq : 0 < q i)
    (support : ∀ j, p j = 0 → q j = 0) : False :=
  (ne_of_gt hq) (support i hp)

/-- Finite value of an optional signal: keeping an old action is still allowed. -/
theorem optional_signal_value {S A : Type*} [Fintype S]
    (p : S → ℝ) (u : A → S → ℝ) (best : S → A) (old : A)
    (hp : ∀ s, 0 ≤ p s)
    (hb : ∀ s, u old s ≤ u (best s) s) :
    (∑ s, p s * u old s) ≤ ∑ s, p s * u (best s) s := by
  exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hb s) (hp s))

/-- Independent conditional channels compose associatively as row kernels. -/
theorem channel_comp_assoc {W X Y Z : Type*} [Fintype X] [Fintype Y]
    (k : W → X → ℝ) (l : X → Y → ℝ) (m : Y → Z → ℝ) (w : W) (z : Z) :
    (∑ y, (∑ x, k w x * l x y) * m y z) =
      ∑ x, k w x * (∑ y, l x y * m y z) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

#print axioms complexity_boundary_support
#print axioms no_finite_tilt_at_boundary
#print axioms individually_not_jointly_preservable
#print axioms no_positive_candidate_on_zero_face
#print axioms optional_signal_value
#print axioms channel_comp_assoc

end Foundation.EpistemologyAudit
