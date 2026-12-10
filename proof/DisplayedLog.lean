import DisplayedKL
import PositiveLogScore
set_option genInjectivity false
namespace Edition.DisplayedKL
open Probability OperationalReadout ReadoutAccountingComposition
open OperationalJoin (OrderLaws)
open Optimization FilterReal

private theorem positive_difference {u v : Nat} (h : u<v) : 0<v-u := by
  induction u generalizing v with
  | zero => exact (Nat.sub_zero v).symm ▸ h
  | succ u ih =>
    cases v with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ v => exact (Nat.succ_sub_succ v u).symm ▸ ih (Nat.lt_of_succ_lt_succ h)

def signedProbe (u v n : Nat) (hn : 0<n) : Probe :=
  if h : u<v then .negative ⟨v-u,n,hn⟩ (positive_difference h) else .nonnegative ⟨u-v,n,hn⟩

universe a b e
variable {S : Type a} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type b} {K : Type e} {B : Events E} {f : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (P : PresentedJoin.Presentation C)
variable (rows : MarkedAccounting.Rows R) (F : WeakObservations.Sections C O f)
variable (D : WeakObservations.JointReadings R (OperationalProduct.topology C O))
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (nd : A.atoms.Nodup)
variable (cell : X → E) (cover : Partition B cell A.atoms B.top)
variable (right : ∀ y i, B.below (B.meet y (cell i)) (cell i)) (c : K) (z : Mark R c)
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))

/-- The positive fraction uses the numerator and denominator of the integer
cost calculated on the very same prior and reached context. -/
def computedRatio : PositiveLog.Ratio :=
  let scale := PresentedJoin.countedScale C O P R rows F D
  let q := posterior scale cell c z
  let p := row scale cell c
  let v := row_recovered C O R A cell cover P rows F D
  have hq : 0<sumMass A.atoms q.num := (v (R.after c z.val z.property)).1.symm ▸ Nat.zero_lt_succ _
  have hp : 0<sumMass A.atoms p.num := (v c).1.symm ▸ Nat.zero_lt_succ _
  let dom := posterior_dominated scale cell right c z
  PositiveLogScore.reciprocalInput (RationalKL.reciprocal A.atoms q.num p.num hq hp
    ((cost_finite_iff _ _ _ hq).mpr (fun i _ h => dom i h)))

include nd in
theorem marked_signed_log_lower (u v n : Nat) (hn : 0<n) :
    let x := computedRatio C O R P rows F D A cell cover right c z
    let N := sumMass A.atoms (MarkedAccounting.counts R rows cell (R.after c z.val z.property))
    let V := MeasuredEntropy.value C O R P.toLocalLaws A cell cover c z act live
    V.lower (signedProbe u v n hn) ↔ PositiveLog.lower x (u*N) (v*N) n := by
  let scale := PresentedJoin.countedScale C O P R rows F D
  let b := observedValue scale A cell cover right c z
  have comp : (MeasuredEntropy.value C O R P.toLocalLaws A cell cover c z act live).lower (signedProbe u v n hn) ↔
      PositiveLogScore.signedLower b u v n := by
    by_cases neg : u<v
    · unfold signedProbe PositiveLogScore.signedLower
      rw [dite_eq_left neg,ite_eq_left neg]
      exact Iff.rfl
    · unfold signedProbe PositiveLogScore.signedLower
      rw [dite_eq_right neg,ite_eq_right neg]
      exact (marked_interior_rays C O R A nd cell cover c z act live P rows F D right ⟨u-v,n,hn⟩).1
  exact comp.trans (PositiveLogScore.signed_finite A.atoms _ _ _ _ _ u v n hn)

include nd in
theorem marked_signed_power (u v n : Nat) (hn : 0<n) :
    let x := computedRatio C O R P rows F D A cell cover right c z
    let N := sumMass A.atoms (MarkedAccounting.counts R rows cell (R.after c z.val z.property))
    let V := MeasuredEntropy.value C O R P.toLocalLaws A cell cover c z act live
    V.lower (signedProbe u v n hn) ↔ 2^(u*N)*x.den^n < 2^(v*N)*x.num^n :=
  (marked_signed_log_lower C O R P rows F D A nd cell cover right c z act live u v n hn).trans
    (PositiveLog.signed_power_cut _ _ _ _ hn)

include nd in
theorem marked_analytic_upper (t : Fraction) :
    let x := computedRatio C O R P rows F D A cell cover right c z
    let N := sumMass A.atoms (MarkedAccounting.counts R rows cell (R.after c z.val z.property))
    let V := MeasuredEntropy.value C O R P.toLocalLaws A cell cover c z act live
    V.upper (.nonnegative t) ↔ ∃ k : Nat, (PositiveLog.digit x (2^k)+1)*t.den <
      PositiveLog.offset x (2^k)*t.den+t.num*(N*2^k) := by
  let x := computedRatio C O R P rows F D A cell cover right c z
  let b := observedValue (PresentedJoin.countedScale C O P R rows F D) A cell cover right c z
  have eqn (k : Nat) : PositiveLog.digit x (2^k)+1=PositiveLog.offset x (2^k)+b.stream.numerator k :=
    PositiveLogScore.finite_upper_digit A.atoms _ _ _ _ _ k
  have test (k : Nat) : (up b k).lt t ↔
      (PositiveLog.digit x (2^k)+1)*t.den < PositiveLog.offset x (2^k)*t.den+t.num*(b.divisor*2^k) := by
    rw [eqn k, Nat.mul_comm (_+_) t.den,Nat.mul_add,Nat.mul_comm t.den (PositiveLog.offset _ _),Nat.mul_comm t.den (b.stream.numerator k)]
    exact ⟨fun h => Nat.add_lt_add_left h _, Nat.lt_of_add_lt_add_left⟩
  exact (marked_interior_rays C O R A nd cell cover c z act live P rows F D right t).2.trans
    ⟨fun ⟨k,h⟩ => ⟨k,(test k).mp h⟩,fun ⟨k,h⟩ => ⟨k,(test k).mpr h⟩⟩

end Edition.DisplayedKL
#print axioms Edition.DisplayedKL.computedRatio
#print axioms Edition.DisplayedKL.marked_signed_log_lower
#print axioms Edition.DisplayedKL.marked_signed_power
#print axioms Edition.DisplayedKL.marked_analytic_upper
