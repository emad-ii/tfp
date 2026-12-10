import PositiveLogGrid
import Edition.LogOrder

set_option genInjectivity false
namespace PositiveLogScore
universe u
open PositiveLog Edition
open Edition.PointScore Edition.Optimization
open Edition.Arithmetic (mul_assoc)

def reciprocalInput (x : Mass) : PositiveLog.Ratio :=
  ⟨x.den,x.num,Nat.lt_of_lt_of_le x.positive x.bounded,x.positive⟩

/-- The existing nonnegative operator provides natural probes. Extend
these to signed probes by the order on a nonnegative value. -/
def signedLower (b : RationalKL.BitValue) (u v n : Nat) : Prop :=
  if u<v then True else LogOrder.lowerCut b (u-v) n

theorem power2Strict {i j : Nat} (h : i<j) : 2^i<2^j := by
  have grow : 2^i<2^(i+1) := by
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le grow (Nat.pow_le_pow_right (by decide) h)

theorem negative (r : PositiveLog.Ratio) (ordered : r.den≤r.num) (u v n : Nat) (hn : 0<n) (h : u<v) :
    lower r u v n := by
  apply (signed_power_cut _ _ _ _ hn).mpr
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (power2Strict h) (Nat.pow_pos r.den_pos))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered n))

theorem bracket_nonnegative (x : Mass) (f : Nat) (hf : 0<f) (m n : Nat) (hn : 0<n) :
    LogOrder.lowerCut ⟨f,hf,LogReal.minusLogTwo x⟩ m n ↔
      lower (reciprocalInput x) (m*f) 0 n := by
  refine (LogOrder.bracket_cut_iff x f hf m n).trans ?_
  apply Iff.trans _ (signed_power_cut _ _ _ _ hn).symm
  change (x.num^n*2^(m*f)<x.den^n) ↔ (2^(m*f)*x.num^n < 2^0*x.den^n)
  rw [Nat.mul_comm (x.num^n),Nat.pow_zero,Nat.one_mul]

private theorem addDiff (a b : Nat) (le : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero,Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ b => rw [Nat.succ_sub_succ,Nat.succ_add,ih b (Nat.le_of_succ_le_succ le)]

theorem signed_bracket (x : Mass) (f : Nat) (hf : 0<f) (u v n : Nat) (hn : 0<n) :
    signedLower ⟨f,hf,LogReal.minusLogTwo x⟩ u v n ↔
      lower (reciprocalInput x) (u*f) (v*f) n := by
  unfold signedLower
  by_cases neg : u<v
  · rw [ite_eq_left neg]
    exact ⟨fun _ => negative _ x.bounded _ _ _ hn (Nat.mul_lt_mul_of_pos_right neg hf),fun _ => True.intro⟩
  · rw [ite_eq_right neg]
    have le := Nat.le_of_not_gt neg
    have eq : u*f=v*f+((u-v)*f) := by
      rw [←addMul,addDiff _ _ le]
    have sh := cancel_shift (reciprocalInput x) ((u-v)*f) 0 n (v*f) hn
    rw [Nat.add_zero,←eq] at sh
    exact (bracket_nonnegative x f hf (u-v) n hn).trans sh.symm

/-- Agreement for every signed probe at the original internally
exponentiated integer code, divided by its own final-law total. -/
theorem signed_finite {X : Type u} (xs : List X) (q p : X → Nat)
    (hq : 0<sumMass xs q) (hp : 0<sumMass xs p) (hf : (cost xs q p).finite) (u v n : Nat) (hn : 0<n) :
    signedLower (RationalKL.finiteValue xs q p hq hp hf) u v n ↔
      lower (reciprocalInput (RationalKL.reciprocal xs q p hq hp hf))
        (u*sumMass xs q) (v*sumMass xs q) n :=
  signed_bracket _ _ hq _ _ _ hn

/-- The native and independently computed upper endpoint coincide at
every integer resolution after the explicit sign offset is removed. -/
theorem digit_identification (x : Mass) (n : Nat) (hn : 0<n) :
    digit (reciprocalInput x) n+1=offset (reciprocalInput x) n+LogBracket.upper x n := by
  let r := reciprocalInput x
  let j := digit r n
  let s := offset r n
  let U := LogBracket.upper x n
  have test (m : Nat) : m<U ↔ m+s≤j := by
    apply (LogOrder.cut_iff_lt_upper x m n).symm.trans
    have eq := (signed_power_cut r m 0 n hn).symm
    change (2^m*x.num^n<2^0*x.den^n) ↔ m+s≤0+j at eq
    rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.mul_comm (2^m)] at eq
    exact eq
  have hi : j<U+s := Nat.lt_of_not_ge fun bad => Nat.lt_irrefl U ((test U).mpr bad)
  have lo : U+s≤j+1 := by
    cases eqU : U with
    | zero =>
      rw [Nat.zero_add]
      cases eqS : s with
      | zero => exact Nat.zero_le _
      | succ k =>
        have neg := negative r x.bounded 0 1 n hn (by decide)
        change 0+s≤1+j at neg
        rw [eqS,Nat.zero_add,Nat.add_comm 1 j] at neg
        exact neg
    | succ k =>
      have h := (test k).mp (eqU.symm ▸ Nat.lt_succ_self k)
      rw [Nat.succ_add]
      exact Nat.succ_le_succ h
  rw [Nat.add_comm (offset _ _)]
  exact Nat.le_antisymm hi lo

theorem finite_upper_digit {X : Type u} (xs : List X) (q p : X → Nat)
    (hq : 0<sumMass xs q) (hp : 0<sumMass xs p) (hf : (cost xs q p).finite) (k : Nat) :
    let r := reciprocalInput (RationalKL.reciprocal xs q p hq hp hf)
    digit r (2^k)+1=offset r (2^k)+(RationalKL.finiteValue xs q p hq hp hf).stream.numerator k :=
  digit_identification _ _ (Nat.pow_pos (by decide))

end PositiveLogScore
#print axioms PositiveLogScore.power2Strict
#print axioms PositiveLogScore.negative
#print axioms PositiveLogScore.bracket_nonnegative
#print axioms PositiveLogScore.signed_bracket
#print axioms PositiveLogScore.signed_finite
#print axioms PositiveLogScore.digit_identification
#print axioms PositiveLogScore.finite_upper_digit
