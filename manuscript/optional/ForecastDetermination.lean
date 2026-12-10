import Foundation.InformationCharacterization

/-! The forecast loss already exists in the paper's accounting proof:
score a realised atom by the cost of going from the forecast to certainty.
The two diagonal decompositions give regret directly, before identifying KL. -/

open scoped BigOperators
open Foundation.Information

noncomputable section
namespace Foundation.ForecastDetermination

variable {Ω : Type} [Fintype Ω]

def expectedLoss (A : Accounting) (truth forecast : Ω → ℝ) : ℝ :=
  ∑ i, truth i * A.cost (point i) forecast

theorem regret_eq_cost (A : Accounting) {q p : Ω → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (supported : Dominated q p) :
    expectedLoss A q p - expectedLoss A q q = A.cost q p := by
  rw [cost_from_points A hq hp supported]
  simp only [expectedLoss, mul_sub, Finset.sum_sub_distrib]

/-- Truth is the unique optimum among forecasts that give positive mass
to every event with positive true mass. -/
theorem strict_truthfulness (A : Accounting) {q p : Ω → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (supported : Dominated q p) :
    expectedLoss A q q < expectedLoss A q p ↔ q ≠ p := by
  rw [← sub_pos, regret_eq_cost A hq hp supported]
  constructor
  · intro hne he
    subst p
    exact (lt_irrefl (0 : ℝ)) (by simpa only [A.self q hq] using hne)
  · exact A.positive q p hq hp supported

theorem common_log_loss (A : Accounting) {p : Ω → ℝ}
    (hp : IsLaw p) (i : Ω) (hi : 0 < p i) :
    A.cost (point i) p = -Real.log (p i) * A.atomScore (Real.exp (-1)) :=
  cost_point_log A hp i hi

#print axioms regret_eq_cost
#print axioms strict_truthfulness
#print axioms common_log_loss
end Foundation.ForecastDetermination
