import CellSumCut
set_option genInjectivity false
namespace CellLog.Control
open Edition.Optimization

def L : List Nat := [0,1,2,3]
def q : Nat → Nat | 0 => 2 | 1 => 1 | _ => 0
def p : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0

private theorem supported : Supported L q p := by
  intro i _ active
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact (Nat.lt_irrefl _ active).elim

theorem currents :
    (cost L q p).numerator=256 ∧ (cost L q p).denominator=54 ∧
    (q 2=0 ∧ 0<p 2) ∧ (q 3=0 ∧ p 3=0) := by decide

theorem signed_cells :
    let r := cell q p (sumMass L q) (sumMass L p)
    PositiveLog.lower (r 0) 1 0 1 ∧
    (PositiveLog.lower (r 1) 0 1 1 ∧ ¬PositiveLog.lower (r 1) 0 0 1) := by
  unfold PositiveLog.lower
  decide

set_option maxRecDepth 30000 in
/-- The 2/3 bound is recognized using only separate cell digits at resolution 15. -/
theorem lower_two_thirds : meanCut L q p 2 0 3 :=
  ⟨5,by decide,by decide⟩

theorem not_three_quarters : ¬ meanCut L q p 3 0 4 := by
  intro hit
  have hq : 0<sumMass L q := by decide
  have hp : 0<sumMass L p := by decide
  have h := (signed_sum_iff L q p hq hp supported 3 0 4 (by decide)).mpr hit
  have ind := (PositiveLogScore.signed_finite _ _ _ _ _ _ _ _ _ (by decide)).mp h
  have power := (PositiveLog.signed_power_cut _ _ _ _ (by decide)).mp ind
  exact (by decide : ¬ 2^9*54^4 < 2^0*256^4) power

#print axioms currents
#print axioms signed_cells
#print axioms lower_two_thirds
#print axioms not_three_quarters
end CellLog.Control
