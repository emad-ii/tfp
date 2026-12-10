import Mathlib

namespace Foundation.PosteriorKLSupport
open scoped BigOperators

noncomputable section

/-- Real finite KL on the branch where q is positive on the support of p. -/
def finiteKL {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ j, p j * Real.log (p j / q j)

/-- On any fixed finite true support, a common finite KL upper bound
gives a strictly positive lower bound on each candidate coordinate. -/
theorem KL_ball_coordinate_floor {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (ε : ℝ) (i : ι) (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hsupport : ∀ j, 0 < p j → 0 < q j)
    (hi : 0 < p i) (hKL : finiteKL p q ≤ ε) :
    Real.exp (((∑ j, p j * Real.log (p j)) - ε) / p i) ≤ q i := by
  have hsplit (j : ι) :
      p j * Real.log (p j / q j) =
        p j * Real.log (p j) - p j * Real.log (q j) := by
    by_cases h : p j = 0
    · simp [h]
    · have hpos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm h)
      rw [Real.log_div h (hsupport j hpos).ne', mul_sub]
  have htotal :
      finiteKL p q = (∑ j, p j * Real.log (p j)) - ∑ j, p j * Real.log (q j) := by
    simp only [finiteKL, hsplit, Finset.sum_sub_distrib]
  rw [htotal] at hKL
  have hpart : ∑ j, p j * Real.log (q j) ≤ p i * Real.log (q i) := by
    have hminus : ∀ j, 0 ≤ -(p j * Real.log (q j)) := by
      intro j
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp j)
        (Real.log_nonpos (hq j).1 (hq j).2))
    have h := Finset.single_le_sum (f := fun j ↦ -(p j * Real.log (q j)))
      (fun j _ ↦ hminus j) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at h
    exact neg_le_neg_iff.mp h
  have hlog : ((∑ j, p j * Real.log (p j)) - ε) / p i ≤ Real.log (q i) := by
    apply (div_le_iff₀ hi).2
    linarith
  simpa only [Real.exp_log (hsupport i hi)] using Real.exp_le_exp.mpr hlog

/-- The log ratio is only read on the support of the true law. -/
def supportLogRatio {ι : Type*} (p q : ι → ℝ) (i : ι) : ℝ :=
  if 0 < p i then Real.log (q i / p i) else 0

/-- One candidate-independent bound works simultaneously at every
coordinate of a finite true support. -/
theorem uniform_KL_ball_log_ratio {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (ε : ℝ) (hp : ∀ j, 0 ≤ p j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ι → ℝ, (∀ j, 0 ≤ q j ∧ q j ≤ 1) →
      (∀ j, 0 < p j → 0 < q j) → finiteKL p q ≤ ε →
      ∀ i, |supportLogRatio p q i| ≤ M := by
  let L (j : ι) := ((∑ k, p k * Real.log (p k)) - ε) / p j
  let bnd (j : ι) := |Real.log (p j)| + |L j|
  refine ⟨∑ j, bnd j, Finset.sum_nonneg (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)), ?_⟩
  intro q hq hsupport hKL i
  by_cases hi : 0 < p i
  · have hlog : L i ≤ Real.log (q i) := by
      have h := KL_ball_coordinate_floor p q ε i hp hq hsupport hi hKL
      rw [← Real.exp_log (hsupport i hi)] at h
      exact Real.exp_le_exp.mp h
    have hqlog : Real.log (q i) ≤ 0 := Real.log_nonpos (hq i).1 (hq i).2
    have habsq : |Real.log (q i)| ≤ |L i| := by
      rw [abs_of_nonpos hqlog]
      exact (neg_le_neg hlog).trans (neg_le_abs _)
    rw [supportLogRatio, ite_eq_left hi, Real.log_div (hsupport i hi).ne' hi.ne']
    calc
      |Real.log (q i) - Real.log (p i)| ≤ |Real.log (q i)| + |Real.log (p i)| := abs_sub _ _
      _ ≤ bnd i := by
        dsimp [bnd]
        linarith
      _ ≤ ∑ j, bnd j := Finset.single_le_sum (f := bnd)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  · simp only [supportLogRatio, ite_eq_right hi, abs_zero]
    exact Finset.sum_nonneg (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

#print axioms uniform_KL_ball_log_ratio
#print axioms KL_ball_coordinate_floor

end
end Foundation.PosteriorKLSupport
