import CellMean
import PositiveLogScore
set_option genInjectivity false
namespace CellLog
open Edition.Optimization
open Edition.Arithmetic (mul_assoc)
open PositiveLog (digit offset powerMul powerAdd productPower)
universe u
variable {X : Type u}

private theorem stack (u v B : Nat) : 2^u*(2^v*B)=2^(u+v)*B :=
  (mul_assoc _ _ _).symm.trans (congrArg (·*B) (powerAdd 2 u v).symm)

private theorem shift (u v B : Nat) : (2^u*B)*2^v=2^(u+v)*B :=
  (PositiveLog.shuffle _ _ _).trans (congrArg (·*B) (powerAdd 2 u v).symm)

private theorem lower_read {x y u v A B : Nat} (hB : 0<B)
    (bound : 2^u*B ≤ 2^v*A) (test : x+v<y+u) :
    2^x*B<2^y*A := by
  have t := Nat.mul_lt_mul_of_pos_right (PositiveLogScore.power2Strict test) hB
  have t' := Nat.lt_of_lt_of_le t ((stack y u B) ▸ (Nat.mul_le_mul_left (2^y) bound))
  rw [stack y v A,Nat.add_comm x v,Nat.add_comm y v,←stack,←stack] at t'
  exact (PositiveLog.cancelStrictRight (a:=2^x*B) (b:=2^y*A) (Nat.pow_pos (by decide : 0<2) (n:=v))).mp
    ((Nat.mul_comm (2^v) (2^x*B)) ▸ (Nat.mul_comm (2^v) (2^y*A)) ▸ t')

private theorem upper_read {x y u v A B Q : Nat}
    (bound : 2^v*A ≤ 2^(u+Q)*B) (gap : (2^x*B)*2^Q < 2^y*A) :
    x+v<y+u := by
  have t := Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide : 0<2) (n:=v))
  have b := Nat.mul_le_mul_left (2^y) bound
  rw [shift,stack v (x+Q),stack v y,Nat.add_comm v y] at t
  rw [stack y v,stack y (u+Q)] at b
  have t' := Nat.lt_of_lt_of_le t b
  have a : v+(x+Q)=(x+v)+Q :=
    (Nat.add_assoc _ _ _).symm.trans (congrArg (·+Q) (Nat.add_comm v x))
  rw [a,←Nat.add_assoc y u Q] at t'
  exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right bad Q))) t'

private theorem amplify {b a W : Nat} (hb : 0<b) (hit : b<a) (hW : 0<W) :
    ∃ t, 0<t ∧ b^t*2^W < a^t := by
  have big := PositiveLog.powerStrict (Edition.LogSeparation.strict_power_gap hb hit) hW
  rw [productPower,←powerMul,←powerMul] at big
  exact ⟨_,Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) hW,big⟩

private theorem scaleBase (x A n t : Nat) : (2^x*A^n)^t=2^(x*t)*A^(n*t) := by
  rw [productPower,powerMul,powerMul]

/-- A cut computed solely from the observed cell ratios: at some common
refinement the weighted lower endpoints beat the rational probe strictly. -/
def meanCut (L : List X) (q p : X → Nat) (u v n : Nat) : Prop :=
  let Q := sumMass L q
  let r := cell q p Q (sumMass L p)
  ∃ t, 0<t ∧ (u*Q)*t + weightedSum L q (fun i => offset (r i) (n*t)) <
              (v*Q)*t + weightedSum L q (fun i => digit (r i) (n*t))

/-- All signed rational tests compare with the normalized sum of independently
computed cell logarithms. This includes cells with strictly negative logarithm. -/
theorem signed_sum_iff (L : List X) (q p : X → Nat) (hq : 0<sumMass L q)
    (hp : 0<sumMass L p) (s : Supported L q p) (u v n : Nat) (hn : 0<n) :
    PositiveLogScore.signedLower
      (Edition.RationalKL.finiteValue L q p hq hp ((cost_finite_iff L q p hq).mpr s)) u v n ↔
      meanCut L q p u v n := by
  let hf := (cost_finite_iff L q p hq).mpr s
  let c := cost L q p
  let Q := sumMass L q
  let r := cell q p Q (sumMass L p)
  let x := u*Q
  let y := v*Q
  apply (PositiveLogScore.signed_finite L q p hq hp hf u v n hn).trans
  apply (PositiveLog.signed_power_cut _ _ _ _ hn).trans
  change (2^x*c.denominator^n < 2^y*c.numerator^n) ↔ _
  constructor
  · intro hit
    have hb := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=x)) (Nat.pow_pos (n:=n) hf)
    obtain ⟨t,ht,gap⟩ := amplify hb hit hq
    rw [scaleBase,scaleBase] at gap
    have bound := (cell_mean_grid L q p hq hp s (n*t) (Nat.mul_pos hn ht)).2
    exact ⟨t,ht,upper_read bound gap⟩
  · rintro ⟨t,ht,test⟩
    have bound := (cell_mean_grid L q p hq hp s (n*t) (Nat.mul_pos hn ht)).1
    have hit := lower_read (Nat.pow_pos (n:=n*t) hf) bound test
    change 2^(x*t)*c.denominator^(n*t)<2^(y*t)*c.numerator^(n*t) at hit
    rw [←scaleBase,←scaleBase] at hit
    exact (PositiveLog.powers_strict_iff _ _ _ ht).mp hit

#print axioms signed_sum_iff
end CellLog
