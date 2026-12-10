import Foundation.AccountingDeletion
import Foundation.BooleanCascade
import Foundation.Existence
import Foundation.MURootAudit
import Foundation.ProjectionExtensions
import Mathlib

/-! # Negative controls for the determination

These fixtures stress the premises. They are not extra inputs to the
theorems or additional claims about philosophy.
-/

open scoped unitInterval

namespace IntelligentEpistemology

/-- A finite raw image cannot be dense on the whole unit interval.
Thus even a large finite event table is not a substitute for the ambient
calibration hypotheses. -/
theorem finiteImageNotDense {Input : Type*} [Finite Input]
    (read : Input → unitInterval) :
    ¬ Dense (Set.range read) := by
  intro dense
  have finite := Set.finite_range read
  have closed : IsClosed (Set.range read) := finite.isClosed
  have all : Set.range read = Set.univ := closed.closure_eq.symm.trans dense.closure_eq
  let : Infinite unitInterval := (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).to_subtype
  exact Set.infinite_univ (all ▸ finite)

/-- Squared loss is symmetric under relabelling, positive off the
diagonal and zero on it. A fair outer split duplicates each branch;
its joint squared loss halves instead of obeying the weighted chain rule. -/
theorem squaredLossFailsWeightedChain :
    (4 : ℚ) * (1 / 4) ^ 2 ≠
      (1 / 2) * (2 * (1 / 2) ^ 2) + (1 / 2) * (2 * (1 / 2) ^ 2) := by
  norm_num

/-- Squaring is continuous, normalized and preserves multiplication, but
it fails even the half-plus-half disjoint join. Product preservation alone
does not single out the additive scale. -/
theorem squarePreservesProductsNotAddition :
    (∀ a b : ℝ, (a * b)^2 = a^2 * b^2) ∧
      ((1 / 2 : ℝ) + 1 / 2)^2 ≠ (1 / 2 : ℝ)^2 + (1 / 2)^2 := by
  constructor
  · intro a b
    ring
  · norm_num

/-- Additivity without a unit leaves different reports on the same scalar. -/
theorem additiveWithoutNormalizationDoesNotFixUnit :
    (∀ a b : ℝ, 2 * (a + b) = 2 * a + 2 * b) ∧ (2 : ℝ) * 1 ≠ 1 := by
  constructor
  · intro a b
    ring
  · norm_num

end IntelligentEpistemology

#print axioms IntelligentEpistemology.finiteImageNotDense
#print axioms IntelligentEpistemology.squaredLossFailsWeightedChain
#print axioms IntelligentEpistemology.squarePreservesProductsNotAddition
#print axioms IntelligentEpistemology.additiveWithoutNormalizationDoesNotFixUnit
#print axioms Foundation.Root.reflexive_without_consistent
#print axioms Foundation.Root.consistent_without_valid
#print axioms Foundation.MURootAudit.same_MU_witness_no_point
#print axioms Foundation.BooleanCascade.marginally_dense_pairs_do_not_determine_continuous_law
#print axioms Foundation.AccountingDeletion.removing_self_allows_nonzero_baseline
#print axioms Foundation.AccountingDeletion.removing_positivity_allows_zero_change
#print axioms Foundation.ProjectionExtensions.all_infinite_is_not_finite
