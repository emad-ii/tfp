import Thermodynamics.StructuralStress

open scoped BigOperators
namespace Sphere.Thermodynamics

/-- A nonnegative transition matrix has zero mean-square energy change at
every starting microstate exactly when all its nonzero edges preserve energy.
The statement is stronger than preservation of the mean. -/
theorem shell_preserving_iff_zero_square_change {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (E : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    (∀ i j, 0 < K i j → E j = E i) ↔
      (∀ i, ∑ j, K i j * (E j - E i)^2 = 0) := by
  constructor
  · intro h i
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : K i j = 0
    · simp [hj]
    · simp [h i j (lt_of_le_of_ne (hK i j) (Ne.symm hj))]
  · intro h i j hj
    have hterm (k : ι) (_ : k ∈ (Finset.univ : Finset ι)) :
        0 ≤ K i k * (E k - E i)^2 := mul_nonneg (hK i k) (sq_nonneg _)
    have hjle := Finset.single_le_sum hterm (Finset.mem_univ j)
    rw [h i] at hjle
    have hz : K i j * (E j - E i)^2 = 0 :=
      le_antisymm hjle (mul_nonneg hj.le (sq_nonneg _))
    have hz' := (mul_eq_zero.mp hz).resolve_left hj.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz')

#print axioms shell_preserving_iff_zero_square_change
end Sphere.Thermodynamics
