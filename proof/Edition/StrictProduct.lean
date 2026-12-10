import Edition.CalibratedContinuity
set_option genInjectivity false

namespace Edition.StrictProduct
open Probability OperationalJoin CalibratedContinuity
universe u v w
variable {S : Type u} {G : Grid S}

private theorem center {C : MarkedOrder G} {x U} (b : Box C x U) : U x := by
  induction b with
  | whole => trivial
  | low _ h | high _ h => exact h
  | meet _ _ h k => exact ⟨h,k⟩

private theorem rowGap (C : MarkedOrder G) {x y : S} (xy : C.lt x y) :
    ∃ d i j, i < j ∧ j ≤ d+1 ∧ C.le x (G.mark d i) ∧ C.le (G.mark d j) y := by
  obtain ⟨e,m,hm,xm,my⟩ := C.between xy
  obtain ⟨h,n,hn,mn,ny⟩ := C.between my
  obtain ⟨d,i,j,hi,hj,ei,ej⟩ := commonDenom C e m h n hm hn
  have separated : C.lt (G.mark d i) (G.mark d j) := ei.symm ▸ ej.symm ▸ mn
  have ij := Nat.lt_of_not_ge (fun (v : j ≤ i) =>
    C.incompatible separated ((C.markedOrder _ _ _ _ hj hi).mpr (Nat.mul_le_mul_right _ v)))
  exact ⟨d,i,j,ij,hj,ei.symm ▸ C.weak xm,ej.symm ▸ C.weak ny⟩

/-- Enclose a positive fixed operand on a row whose lower tick exceeds the
three-tick error multiplied by any requested input numerator. -/
theorem positiveBracket (C : MarkedOrder G) (O : OrderLaws C) {z : S}
    (positive : C.lt G.bottom z) (m : Nat) :
    ∃ D l h, l ≤ D+1 ∧ h ≤ D+1 ∧ h ≤ l+3 ∧ 3*m < l ∧
      C.le (G.mark D l) z ∧ C.le z (G.mark D h) := by
  obtain ⟨q,i,hi,bi,iz⟩ := C.between positive
  have ip : 1 ≤ i := by
    cases i with
    | zero => exact False.elim (C.incompatible bi ((G.first q).symm ▸ C.refl _))
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  let K := 3*m+4
  let D := q*K+(3*m+3)
  have dq : D+1 = (q+1)*K := by
    change q*K+(3*m+3)+1 = (q+1)*K
    rw [Nat.succ_mul q K,Nat.add_assoc]
  obtain ⟨l,h,U,hl,hh,span,box,bounds⟩ := meshBracket C O D z
  have b := bounds _ (center box)
  have one := (C.markedOrder q 1 q i (Nat.le_trans ip hi) hi).mpr (Nat.mul_le_mul_right _ ip)
  have products := (C.markedOrder q 1 D h (Nat.le_trans ip hi) hh).mp (C.trans one (C.trans (C.weak iz) b.2))
  rw [Nat.one_mul,dq,Nat.mul_comm (q+1) K] at products
  have kh := Nat.le_of_mul_le_mul_right products (Nat.zero_lt_succ q)
  have size : (3*m+1)+3 ≤ l+3 := Nat.le_trans kh span
  have lower : 3*m < l := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ size))
  exact ⟨D,l,h,hl,hh,span,lower,b⟩

/-- Strict separation of the two products is certified by two integer ticks. -/
theorem separatedTicks {h l m n : Nat} (span : h ≤ l+3) (small : 3*m < l) (gap : m < n) :
    h*m < l*n := by
  calc
    h*m ≤ (l+3)*m := Nat.mul_le_mul_right _ span
    _ = l*m+3*m := by rw [Nat.mul_comm (l+3) m,Nat.mul_add,Nat.mul_comm m l,Nat.mul_comm m 3]
    _ < l*m+l := Nat.add_lt_add_left small _
    _ = l*(m+1) := (Nat.mul_succ l m).symm
    _ ≤ l*n := Nat.mul_le_mul_left l gap

private theorem validProduct {d i e j : Nat} (hi : i ≤ d+1) (hj : j ≤ e+1) :
    i*j ≤ (d*(e+1)+e)+1 := by
  have len : (d*(e+1)+e)+1 = (d+1)*(e+1) := by rw [Nat.succ_mul d (e+1),Nat.add_assoc]
  exact len.symm ▸ Nat.mul_le_mul hi hj

/-- On the original marked carrier multiplication is strictly increasing
in each input when the other input is strictly above bottom. -/
theorem strict_factors (C : MarkedOrder G) (O : OrderLaws C) (f : S → S → S)
    (mono : MonotonePair C f) (table : ProductTable G f) {x y z}
    (positive : C.lt G.bottom z) (xy : C.lt x y) :
    C.lt (f z x) (f z y) ∧ C.lt (f x z) (f y z) := by
  obtain ⟨d,m,n,mn,hn,xm,ny⟩ := rowGap C xy
  have hm := Nat.le_trans (Nat.le_of_lt mn) hn
  obtain ⟨D,l,h,hl,hh,span,large,lz,zh⟩ := positiveBracket C O positive m
  have gap := separatedTicks span large mn
  have forward := strictMark C (D*(d+1)+d) (h*m) (l*n) gap (validProduct hl hn)
  have swapped : m*h < n*l := Nat.mul_comm h m ▸ Nat.mul_comm l n ▸ gap
  have backward := strictMark C (d*(D+1)+D) (m*h) (n*l) swapped (validProduct hn hl)
  exact ⟨O.le_lt (table D h d m hh hm ▸ mono zh xm)
           (O.lt_le forward (table D l d n hl hn ▸ mono lz ny)),
         O.le_lt (table d m D h hm hh ▸ mono xm zh)
           (O.lt_le backward (table d n D l hn hl ▸ mono ny lz))⟩

open OperationalProduct

/-- For the actual readings the rational table is calculated from the
retained history; both strict input comparisons use that very operation. -/
theorem actual_strict_factors (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {E : Type v} {K : Type w} {B : OperationalReadout.Events E} {f : S → S → S}
    (R : OperationalReadout.Raw (K := K) B G.bottom G.top G.join f)
    (F : Sections C O f) (D : JointReadings R (topology C O)) {x y z}
    (positive : C.lt G.bottom z) (xy : C.lt x y) :
    C.lt (f z x) (f z y) ∧ C.lt (f x z) (f y z) :=
  strict_factors C O f (fun {_a b c _d} ac bd => C.trans (F.leftMono b ac) (F.rightMono c bd))
    (RationalSection.actual_table C O J R F D) positive xy

end Edition.StrictProduct
#print axioms Edition.StrictProduct.positiveBracket
#print axioms Edition.StrictProduct.separatedTicks
#print axioms Edition.StrictProduct.strict_factors
#print axioms Edition.StrictProduct.actual_strict_factors
