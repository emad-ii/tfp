import Edition.RationalChain
import PositiveLogScore
set_option genInjectivity false

namespace Edition.BranchBitCalibration
open Optimization

/-- The value of every unsigned probe and every signed rational probe. The signed
numerator is u-v, and n is its explicitly positive denominator. -/
def ExactBits (value : RationalKL.BitValue) (k : Nat) : Prop :=
  (∀ m n, LogOrder.lowerCut value m n ↔ m<k*n) ∧
    ∀ u v n, 0<n → (PositiveLogScore.signedLower value u v n ↔ u<v+k*n)

private theorem add_diff (a b : Nat) (h:a≤b) : (b-a)+a=b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero,Nat.add_zero]
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ,Nat.add_succ,ih b (Nat.le_of_succ_le_succ h)]

theorem all_probes (value : RationalKL.BitValue) (k : Nat)
    (cuts : ∀ m n, LogOrder.lowerCut value m n ↔ m<k*n) : ExactBits value k := by
  refine ⟨cuts,fun u v n _=> ?_⟩
  unfold PositiveLogScore.signedLower
  cases Nat.lt_or_ge u v with
  | inl low =>
    rw [ite_eq_left low]
    exact ⟨fun _ => Nat.lt_of_lt_of_le low (Nat.le_add_right v _),fun _ => True.intro⟩
  | inr high =>
    rw [ite_eq_right (Nat.not_lt_of_ge high)]
    apply (cuts _ _).trans
    have eq := add_diff v u high
    rw [Nat.add_comm v (k*n)]
    exact ⟨fun h=>eq ▸ Nat.add_lt_add_right h v,fun h=>Nat.lt_of_add_lt_add_right (eq.symm ▸ h)⟩

/-- A dyadic mass is checked by canceling the positive multiplicity from each
integer-power comparison. -/
theorem dyadic_mass (a d k m n : Nat) (pa : 0<a) (ratio : d=a*2^k) :
    a^n*2^m<d^n ↔ m<k*n := by
  rw [ratio,product_power,←PositiveLog.powerMul]
  constructor
  · intro h
    have strict : 2^m < 2^(k*n) := Nat.lt_of_not_ge fun bad =>
      Nat.not_lt_of_ge (Nat.mul_le_mul_left _ bad) h
    exact Nat.lt_of_not_ge fun bad=>Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) bad) strict
  · exact fun h=>Nat.mul_lt_mul_of_pos_left (PositiveLogScore.power2Strict h) (Nat.pow_pos pa)

def trials : List Bool := [false,true]
def fair (_ : Bool) : Nat := 1
def success (b : Bool) : Nat := if b then 1 else 0

/-- The lists and histograms here are the actual one-trial tables. -/
theorem binary :
    ∃ value, RationalKL.evaluate trials success fair (by decide) (by decide)=some value ∧ ExactBits value 1 := by
  have fin : (cost trials success fair).finite := by exact Nat.zero_lt_one
  let x := RationalKL.reciprocal trials success fair (by decide) (by decide) fin
  refine ⟨_,dite_eq_left fin,all_probes _ 1 (fun m n=> ?_)⟩
  apply (LogOrder.bracket_cut_iff x 1 (by decide) m n).trans
  rw [Nat.mul_one]
  exact dyadic_mass 1 2 1 m n (by decide) rfl

def pairs := RationalChain.grid trials trials
def independent (r : Bool → Nat) := RationalChain.joint r (fun _=>r)

/-- The reference and the reached point are the integer products of the
respective tables of the very same trial. -/
theorem pair :
    ∃ value, RationalKL.evaluate pairs (independent success) (independent fair) (by decide) (by decide)=some value ∧
      ExactBits value 2 := by
  have fin : (cost pairs (independent success) (independent fair)).finite := by exact Nat.zero_lt_one
  let x := RationalKL.reciprocal pairs (independent success) (independent fair) (by decide) (by decide) fin
  refine ⟨_,dite_eq_left fin,all_probes _ 2 (fun m n=> ?_)⟩
  apply (LogOrder.bracket_cut_iff x 1 (by decide) m n).trans
  rw [Nat.mul_one]
  exact dyadic_mass 1 4 2 m n (by decide) rfl

end Edition.BranchBitCalibration
#print axioms Edition.BranchBitCalibration.ExactBits
#print axioms Edition.BranchBitCalibration.all_probes
#print axioms Edition.BranchBitCalibration.dyadic_mass
#print axioms Edition.BranchBitCalibration.binary
#print axioms Edition.BranchBitCalibration.pair
