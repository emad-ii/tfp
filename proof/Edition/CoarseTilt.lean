import Edition.NatArithmetic
set_option genInjectivity false

namespace Edition.CoarseTilt

/-- On a cell with first mass b, the first tilt and the next conditional
factor are b/a and c/b. Their product is c/a by the exact cross equation.
Zero b is handled separately: this weighted product has no conditional
version to select and the surviving joint mass is zero. -/
theorem repairCross (a b c : Nat) :
    (b*c)*a = c*(a*b) := by
  calc
    (b*c)*a = a*(b*c) := Nat.mul_comm _ _
    _ = (a*b)*c := (Edition.Arithmetic.mul_assoc _ _ _).symm
    _ = c*(a*b) := Nat.mul_comm _ _

/-- Normalize actual and compressed coarse weights only when their total
is positive. These cross equations express agreement on every labelled
cell, even those with zero mass; they avoid choosing a null value. -/
private theorem cancelSharedRight (k : Nat) {x y : Nat} (z : x+k=y+k) : x=y := by
  induction k with
  | zero => exact z
  | succ k ih => exact ih (Nat.succ.inj z)

private theorem cancelSharedLeft (k : Nat) {x y : Nat} (e : k+x=k+y) : x=y :=
  cancelSharedRight k ((Nat.add_comm x k).trans (e.trans (Nat.add_comm k y)))

private theorem addBoth {a b c d : Nat} (h : a=c) (j : b=d) : a+b=c+d :=
  (congrArg (·+b) h).trans (congrArg (c+·) j)

theorem twoCellCross (a b c d : Nat) :
    (a*(c+d)=c*(a+b) ∧ b*(c+d)=d*(a+b)) ↔ a*d=c*b := by
  constructor
  · intro h
    apply cancelSharedLeft (a*c)
    calc
      a*c+a*d = a*(c+d) := (Nat.mul_add _ _ _).symm
      _ = c*(a+b) := h.1
      _ = c*a+c*b := Nat.mul_add _ _ _
      _ = a*c+c*b := congrArg (· + c*b) (Nat.mul_comm _ _)
  · intro h
    constructor
    · calc
        a*(c+d) = a*c+a*d := Nat.mul_add _ _ _
        _ = c*a+c*b := addBoth (Nat.mul_comm _ _) h
        _ = c*(a+b) := (Nat.mul_add _ _ _).symm
    · calc
        b*(c+d) = b*c+b*d := Nat.mul_add _ _ _
        _ = d*a+d*b := addBoth
          ((Nat.mul_comm b c).trans (h.symm.trans (Nat.mul_comm a d))) (Nat.mul_comm b d)
        _ = d*(a+b) := (Nat.mul_add _ _ _).symm

theorem changedAction :
    let fineA := 1*1 + 3*3
    let fineB := 1*3 + 3*1
    let coarseA := (1+3)*(1+3)
    let coarseB := (1+3)*(3+1)
    fineA*16 > 9*(fineA+fineB) ∧
    coarseA*16 < 9*(coarseA+coarseB) ∧
    fineA*8 = (fineA+fineB)*5 ∧
    coarseA*2 = coarseA+coarseB := by decide

end Edition.CoarseTilt
#print axioms Edition.CoarseTilt.repairCross
#print axioms Edition.CoarseTilt.twoCellCross
#print axioms Edition.CoarseTilt.changedAction
