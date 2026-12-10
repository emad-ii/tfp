import Edition.CalibratedContinuity

set_option genInjectivity false

namespace Edition.SumCancellation
open Probability OperationalJoin
universe u
variable {S : Type u} {G : Grid S}
variable (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
include C

private theorem box_at_center {x U} (b : Box C x U) : U x := by
  induction b with
  | whole => exact True.intro
  | low _ h | high _ h => exact h
  | meet _ _ a b => exact ⟨a,b⟩

private theorem refined_mark (d i : Nat) (hi : i ≤ d+1) :
    G.mark d i = G.mark (d*4+3) (i*4) := by
  let D := d*4+3
  have den : D+1 = (d+1)*4 := (Nat.succ_mul d 4).symm
  have bound : i*4 ≤ D+1 := den.symm ▸ Nat.mul_le_mul_right 4 hi
  have cross : i*(D+1) = i*4*(d+1) := by
    rw [den,Arithmetic.mul_assoc,Nat.mul_comm 4 (d+1)]
  exact C.antisymm ((C.markedOrder d i D _ hi bound).mpr (Nat.le_of_eq cross))
    ((C.markedOrder D _ d i bound hi).mpr (Nat.le_of_eq cross.symm))

private theorem four_tick_gap {y w : S} (gap : C.lt y w) :
    ∃ D a b, a ≤ D+1 ∧ b ≤ D+1 ∧ a+3 < b ∧ C.le y (G.mark D a) ∧ C.le (G.mark D b) w := by
  obtain ⟨e,m,hm,ym,mw⟩ := C.between gap
  obtain ⟨f,n,hn,mn,nw⟩ := C.between mw
  obtain ⟨d,i,j,hi,hj,ei,ej⟩ := commonDenom C e m f n hm hn
  have ij : i < j := Nat.lt_of_not_ge fun ji => C.incompatible mn
    (ej ▸ ei ▸ (C.markedOrder d j d i hj hi).mpr (Nat.mul_le_mul_right _ ji))
  let D := d*4+3
  have den : D+1 = (d+1)*4 := (Nat.succ_mul d 4).symm
  have distance : i*4+4 ≤ j*4 := (Nat.succ_mul i 4) ▸ Nat.mul_le_mul_right 4 ij
  exact ⟨D,i*4,j*4,den.symm ▸ Nat.mul_le_mul_right _ hi,den.symm ▸ Nat.mul_le_mul_right _ hj,
    distance, (refined_mark C d i hi) ▸ ei.symm ▸ C.weak ym,
    (refined_mark C d j hj) ▸ ej.symm ▸ C.weak nw⟩

include O J

/-- Monotonicity on the partial domain is inherited from the least-upper-bound
description of the joined reading. -/
theorem join_mono {a b c x y z : S} (h : G.join a b c) (k : G.join x y z)
    (ax : C.le a x) (by' : C.le b y) : C.le c z := by
  apply (result_lub C O J h z).mpr
  intro d i j ia jb
  exact (result_lub C O J k z).mp (C.refl z) d i j
    ⟨ia.1,C.trans ia.2 ax⟩ ⟨jb.1,C.trans jb.2 by'⟩

/-- Strict comparison survives adding a shared left operand whenever both
observed sums exist, including on the capacity boundary. -/
theorem strict_right {x y w z v : S} (left : G.join x y z) (right : G.join x w v)
    (gap : C.lt y w) : C.lt z v := by
  obtain ⟨D,a,b,ha,hb,distance,ya,bw⟩ := four_tick_gap C gap
  obtain ⟨l,h,U,hl,hh,width,box,contains⟩ := CalibratedContinuity.meshBracket C O D x
  obtain ⟨lx,xh⟩ := contains x (box_at_center C box)
  have separate : h+a < l+b := by
    have rearrange : (l+3)+a = l+(a+3) := (Nat.add_assoc l 3 a).trans
      (congrArg (l+·) (Nat.add_comm 3 a))
    exact Nat.lt_of_le_of_lt ((rearrange ▸ Nat.add_le_add_right width a) :
      h+a ≤ l+(a+3)) (Nat.add_lt_add_left distance l)
  have cap := J.cap hl hb (J.down ⟨v,right⟩ lx bw)
  have fits := Nat.le_trans (Nat.le_of_lt separate) cap
  have upper := join_mono C O J left (J.insert fits) xh ya
  have lower := join_mono C O J (J.insert cap) right lx bw
  exact O.lt_le (O.le_lt upper (CalibratedContinuity.strictMark C D _ _ separate cap)) lower

/-- Equality of the two observed sums cancels the shared operand. -/
theorem cancel_left {x y w z : S} (left : G.join x y z) (right : G.join x w z) : y = w :=
  C.antisymm
    (C.closedOrder (fun gap => C.incompatible (strict_right C O J right left gap) (C.refl z)))
    (C.closedOrder (fun gap => C.incompatible (strict_right C O J left right gap) (C.refl z)))

#print axioms join_mono
#print axioms strict_right
#print axioms cancel_left
end Edition.SumCancellation
