import Foundation.Updating

open scoped BigOperators Matrix
open Foundation.Information
namespace Foundation.ConditionalCost

private noncomputable def prior : Fin 4 → ℝ := ![1/10, 2/5, 1/4, 1/4]
private noncomputable def opt : Fin 4 → ℝ := ![2/9, 2/9, 5/18, 5/18]

private theorem log_balance :
    Real.log (2/9) - Real.log (1/10) + (Real.log (2/9) - Real.log (2/5)) =
      2 * (Real.log (5/18) - Real.log (1/4)) := by
  rw [← Real.log_div (by norm_num : (2/9 : ℝ) ≠ 0) (by norm_num : (1/10 : ℝ) ≠ 0),
      ← Real.log_div (by norm_num : (2/9 : ℝ) ≠ 0) (by norm_num : (2/5 : ℝ) ≠ 0),
      ← Real.log_div (by norm_num : (5/18 : ℝ) ≠ 0) (by norm_num : (1/4 : ℝ) ≠ 0),
      ← Real.log_mul (by norm_num) (by norm_num), two_mul,
      ← Real.log_mul (by norm_num) (by norm_num)]
  congr 1
  norm_num

private theorem constant_cross (q : Fin 4 → ℝ) (hq : (∑ i, q i) = 1)
    (hc : q 0 = q 1) :
    (∑ i, q i * (Real.log (opt i) - Real.log (prior i))) =
      Real.log (5/18) - Real.log (1/4) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  have ht : q 0 + q 1 + q 2 + q 3 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hq
  calc
    _ = (q 0 + q 1 + q 2 + q 3) * (Real.log (5/18) - Real.log (1/4)) := by
      change q 0 * (Real.log (2/9) - Real.log (1/10)) +
        (q 1 * (Real.log (2/9) - Real.log (2/5)) +
        (q 2 * (Real.log (5/18) - Real.log (1/4)) +
         q 3 * (Real.log (5/18) - Real.log (1/4)))) = _
      rw [← hc]
      linear_combination q 0 * log_balance
    _ = _ := by rw [ht, one_mul]

/-- §12.3(iv) counterexample: imposing fairness only in row A moves its
marginal. On the constraint the optimizer is unique. -/
theorem conditional_constraint_moves_marginal :
    opt 0 + opt 1 = 4/9 ∧ prior 0 + prior 1 = 1/2 ∧
    IsLaw opt ∧ opt 0 = opt 1 ∧
    ∀ q : Fin 4 → ℝ, IsLaw q → q 0 = q 1 →
      kl opt prior ≤ kl q prior ∧ (kl opt prior = kl q prior ↔ q = opt) := by
  have ho : IsLaw opt := by
    constructor
    · intro i; fin_cases i <;> norm_num [opt]
    · norm_num [opt, Fin.sum_univ_succ]
  refine ⟨by norm_num [opt], by norm_num [prior], ho, by norm_num [opt], ?_⟩
  intro q hq hc
  have hqo : Dominated q opt := by
    intro i
    fin_cases i <;> norm_num [opt]
  have hop : Dominated opt prior := by
    intro i
    fin_cases i <;> norm_num [prior]
  have h := kl_pythagorean_of_expectation hqo hop
    ((constant_cross q hq.2 hc).trans (constant_cross opt ho.2 (by norm_num [opt])).symm)
  have hnon := kl_nonneg hq ho hqo
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    exact (kl_eq_zero_iff hq ho hqo).mp (by linarith)
  · rintro rfl
    rfl

#print axioms conditional_constraint_moves_marginal

end Foundation.ConditionalCost
