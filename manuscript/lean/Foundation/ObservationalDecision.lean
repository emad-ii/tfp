import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact binary decision from one observation

The low and high hypotheses assign probabilities `p` and `q` to observing true.
Every binary randomized rule is represented by its two conditional probabilities
`a` and `b` of reporting the low hypothesis after true and false, respectively.
-/

namespace Foundation.ObservationalDecision

def ValidRule (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1

def lowSuccess (p a b : ℝ) : ℝ := p * a + (1 - p) * b

def highSuccess (q a b : ℝ) : ℝ := 1 - q * a - (1 - q) * b

/-- The worst-case success bound is attained, and no randomized rule exceeds it. -/
def HasMinimaxSuccess (p q v : ℝ) : Prop :=
  (∃ a b : ℝ, ValidRule a b ∧ v ≤ lowSuccess p a b ∧ v ≤ highSuccess q a b) ∧
  ∀ a b : ℝ, ValidRule a b → min (lowSuccess p a b) (highSuccess q a b) ≤ v

theorem minimax_of_sum_le_one {p q : ℝ} (hpq : p ≤ q)
    (hq : q ≤ 1) (hs : p + q ≤ 1) :
    HasMinimaxSuccess p q ((1 - p) / (2 - p - q)) := by
  have hd : 0 < 2 - p - q := by linarith
  constructor
  · refine ⟨0, 1 / (2 - p - q), ⟨le_rfl, zero_le_one, by positivity, ?_⟩, ?_, ?_⟩
    · apply (div_le_iff₀ hd).2
      linarith
    · simp [lowSuccess, div_eq_mul_inv]
    · unfold highSuccess
      apply (div_le_iff₀ hd).2
      have h : 1 / (2 - p - q) * (2 - p - q) = 1 := by
        rw [div_mul_cancel₀ _ (ne_of_gt hd)]
      calc
        1 - p ≤ (2 - p - q) - (1 - q) := le_of_eq (by ring)
        _ = (1 - q * 0 - (1 - q) * (1 / (2 - p - q))) * (2 - p - q) := by
          rw [mul_zero, sub_zero, sub_mul, mul_assoc, h, mul_one, one_mul]
  · intro a b hab
    let m := min (lowSuccess p a b) (highSuccess q a b)
    change m ≤ _
    have hl := mul_le_mul_of_nonneg_left
      (show m ≤ lowSuccess p a b from min_le_left _ _) (show 0 ≤ 1 - q by linarith)
    have hh := mul_le_mul_of_nonneg_left
      (show m ≤ highSuccess q a b from min_le_right _ _) (show 0 ≤ 1 - p by linarith)
    have hc : (p - q) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpq) hab.1
    apply (le_div_iff₀ hd).2
    unfold lowSuccess at hl
    unfold highSuccess at hh
    nlinarith only [hl, hh, hc]

theorem minimax_of_one_le_sum {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hs : 1 ≤ p + q) :
    HasMinimaxSuccess p q (q / (p + q)) := by
  have hd : 0 < p + q := by linarith
  constructor
  · refine ⟨(p + q - 1) / (p + q), 1, ⟨?_, ?_, zero_le_one, le_rfl⟩, ?_, ?_⟩
    · exact div_nonneg (by linarith) hd.le
    · exact (div_le_iff₀ hd).2 (by linarith)
    · unfold lowSuccess
      apply (div_le_iff₀ hd).2
      have h : (p + q - 1) / (p + q) * (p + q) = p + q - 1 := by
        rw [div_mul_cancel₀ _ (ne_of_gt hd)]
      rw [mul_one, add_mul, mul_assoc, h]
      exact le_of_eq (by ring)
    · unfold highSuccess
      apply (div_le_iff₀ hd).2
      have h : (p + q - 1) / (p + q) * (p + q) = p + q - 1 := by
        rw [div_mul_cancel₀ _ (ne_of_gt hd)]
      rw [mul_one, sub_mul, sub_mul, mul_assoc, h]
      exact le_of_eq (by ring)
  · intro a b hab
    let m := min (lowSuccess p a b) (highSuccess q a b)
    change m ≤ _
    have hl := mul_le_mul_of_nonneg_left
      (show m ≤ lowSuccess p a b from min_le_left _ _) (hp.trans hpq)
    have hh := mul_le_mul_of_nonneg_left
      (show m ≤ highSuccess q a b from min_le_right _ _) hp
    have hc := mul_le_mul_of_nonneg_left hab.2.2.2 (sub_nonneg.mpr hpq)
    apply (le_div_iff₀ hd).2
    unfold lowSuccess at hl
    unfold highSuccess at hh
    nlinarith only [hl, hh, hc]

/-- Complete answer for ordered Bernoulli hypotheses, including both endpoints. -/
theorem bernoulli_minimax {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    HasMinimaxSuccess p q
      (if p + q ≤ 1 then (1 - p) / (2 - p - q) else q / (p + q)) := by
  split
  · exact minimax_of_sum_le_one hpq hq ‹p + q ≤ 1›
  · exact minimax_of_one_le_sum hp hpq (le_of_lt (lt_of_not_ge ‹¬ p + q ≤ 1›))

theorem one_third_vs_two_thirds :
    HasMinimaxSuccess (1 / 3) (2 / 3) (2 / 3) := by
  have h := minimax_of_sum_le_one (p := 1 / 3) (q := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

/-- A fair coin is optimal when both hypotheses make the same prediction. -/
theorem equal_predictions {p : ℝ} :
    HasMinimaxSuccess p p (1 / 2) := by
  constructor
  · exact ⟨1 / 2, 1 / 2, by norm_num [ValidRule], by unfold lowSuccess; linarith,
      by unfold highSuccess; linarith⟩
  · intro a b _
    by_cases hl : lowSuccess p a b ≤ 1 / 2
    · exact (min_le_left _ _).trans hl
    · apply (min_le_right _ _).trans
      unfold lowSuccess at hl
      unfold highSuccess
      linarith

/-- A one-sided observation channel improves on chance but does not distinguish perfectly. -/
theorem zero_vs_one_half :
    HasMinimaxSuccess 0 (1 / 2) (2 / 3) := by
  have h := minimax_of_sum_le_one (p := 0) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

/-- The complementary one-sided channel exercises the upper branch. -/
theorem one_half_vs_one :
    HasMinimaxSuccess (1 / 2) 1 (2 / 3) := by
  have h := minimax_of_one_le_sum (p := 1 / 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

/-- Disjoint observation laws give perfect discrimination. -/
theorem zero_vs_one : HasMinimaxSuccess 0 1 1 := by
  have h := minimax_of_sum_le_one (p := 0) (q := 1)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

end Foundation.ObservationalDecision
