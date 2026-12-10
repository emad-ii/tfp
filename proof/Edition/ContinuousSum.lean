import Edition.CalibratedContinuity
set_option genInjectivity false

namespace Edition.ContinuousSum
open Probability OperationalJoin CalibratedContinuity
universe u
variable {S : Type u} {G : Grid S}
private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem sameRow (C : MarkedOrder G) {d i j} (hi : i ≤ d+1) (hj : j ≤ d+1) :
    C.le (G.mark d i) (G.mark d j) ↔ i ≤ j :=
  ⟨fun h => Nat.le_of_mul_le_mul_right ((C.markedOrder _ _ _ _ hi hj).mp h) (Nat.zero_lt_succ _),
   fun h => (C.markedOrder _ _ _ _ hi hj).mpr (Nat.mul_le_mul_right _ h)⟩

private theorem scaleSix (C : MarkedOrder G) {d i} (hi : i ≤ d+1) :
    G.mark d i = G.mark (d*6+5) (i*6) := by
  have len : (d*6+5)+1 = (d+1)*6 := (Nat.succ_mul d 6).symm
  have h : i*6 ≤ (d*6+5)+1 := len.symm ▸ Nat.mul_le_mul_right 6 hi
  have e : i*((d*6+5)+1) = (i*6)*(d+1) := by rw [len,Arithmetic.mul_assoc,Nat.mul_comm 6 (d+1)]
  exact C.antisymm ((C.markedOrder _ _ _ _ hi h).mpr (Nat.le_of_eq e))
    ((C.markedOrder _ _ _ _ h hi).mpr (Nat.le_of_eq e.symm))

private theorem boxMem {C : MarkedOrder G} {x U} (b : Box C x U) : U x := by
  induction b with
  | whole => trivial
  | low _ h | high _ h => exact h
  | meet _ _ p q => exact ⟨p,q⟩

/-- Any witnessed rational lower sum is below a point representing the
arithmetic sum. Only the two operand cuts and upper-observation equality enter. -/
theorem lower (C : MarkedOrder G) {x y z : S}
    (h : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z))
    (d i j : Nat) (ix : (sourceCut C x).mem d i) (jy : (sourceCut C y).mem d j) :
    C.le (G.mark d (i+j)) z := by
  apply C.closedOrder
  intro opposite
  obtain ⟨e,n,hn,zn,ns⟩ := C.between opposite
  have bounds := (h.2 e n hn).mp ((sourceCut_upperBound C z e n hn).mpr (C.weak zn))
  exact C.incompatible ns ((C.markedOrder _ _ _ _ (h.1 _ _ _ ix jy) hn).mpr (bounds d i j ix jy))

/-- If two upper operands have an in-range sum on a common rational row,
the sum represents an upper bound of the actual result. -/
theorem upper (C : MarkedOrder G) {x y z : S}
    (h : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z))
    (d I J : Nat) (hI : I ≤ d+1) (hJ : J ≤ d+1) (cap : I+J ≤ d+1)
    (xI : C.le x (G.mark d I)) (yJ : C.le y (G.mark d J)) : C.le z (G.mark d (I+J)) := by
  apply (sourceCut_upperBound C z d (I+J) cap).mp
  apply (h.2 d (I+J) cap).mpr
  intro e i j ix jy
  rw [dist,dist]
  exact Nat.add_le_add ((C.markedOrder _ _ _ _ ix.1 hI).mp (C.trans ix.2 xI))
    ((C.markedOrder _ _ _ _ jy.1 hJ).mp (C.trans jy.2 yJ))

/-- One product box traps all arithmetic sum outputs in a common band
of at most six ticks, even on the unit face. -/
theorem sumBracket (C : MarkedOrder G) (O : OrderLaws C) (d : Nat) {x y z : S}
    (rep : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z)) :
    ∃ L H U V, L ≤ d+1 ∧ H ≤ d+1 ∧ H ≤ L+6 ∧ Box C x U ∧ Box C y V ∧
      ∀ a b c, U a → V b → SumRep (sourceCut C a) (sourceCut C b) (sourceCut C c) →
        C.le (G.mark d L) c ∧ C.le c (G.mark d H) := by
  obtain ⟨i,I,U,hi,hI,sI,bu,inside⟩ := meshBracket C O d x
  obtain ⟨j,J,V,hj,hJ,sJ,bv,inside'⟩ := meshBracket C O d y
  have hL := rep.1 d i j ⟨hi,(inside x (boxMem bu)).1⟩ ⟨hj,(inside' y (boxMem bv)).1⟩
  have span : I+J ≤ (i+j)+6 := by
    have t := Nat.add_le_add sI sJ
    rw [Nat.add_assoc i 3 _,Nat.add_left_comm 3 j 3,← Nat.add_assoc] at t
    exact t
  if cap : I+J ≤ d+1 then
    refine ⟨i+j,I+J,U,V,hL,cap,span,bu,bv,?_⟩
    intro a b c ua vb h
    exact ⟨lower C h d i j ⟨hi,(inside _ ua).1⟩ ⟨hj,(inside' _ vb).1⟩,
      upper C h d I J hI hJ cap (inside _ ua).2 (inside' _ vb).2⟩
  else
    have capped := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge cap)) span
    refine ⟨i+j,d+1,U,V,hL,Nat.le_refl _,capped,bu,bv,?_⟩
    intro a b c ua vb h
    exact ⟨lower C h d i j ⟨hi,(inside _ ua).1⟩ ⟨hj,(inside' _ vb).1⟩,
      (G.last d).symm ▸ pointBelowTop C c⟩

private theorem cancelAdd {a b k : Nat} (h : a+k ≤ b+k) : a ≤ b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem control (C : MarkedOrder G) (O : OrderLaws C) (d l u : Nat) (gap : l < u)
    (hu : u ≤ d+1) {x y z : S} (rep : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z)) :
    ∃ U V, Box C x U ∧ Box C y V ∧ ∀ a b c, U a → V b →
      SumRep (sourceCut C a) (sourceCut C b) (sourceCut C c) →
      (C.le (G.mark d u) z → C.le (G.mark d l) c) ∧ (C.le z (G.mark d l) → C.le c (G.mark d u)) := by
  let D := d*6+5
  have len : D+1 = (d+1)*6 := (Nat.succ_mul d 6).symm
  have hl := Nat.le_trans (Nat.le_of_lt gap) hu
  have lv : l*6 ≤ D+1 := len.symm ▸ Nat.mul_le_mul_right 6 hl
  have uv : u*6 ≤ D+1 := len.symm ▸ Nat.mul_le_mul_right 6 hu
  have gap' : l*6+6 ≤ u*6 := (Nat.succ_mul l 6) ▸ Nat.mul_le_mul_right 6 gap
  obtain ⟨L,H,U,V,hL,hH,span,bu,bv,inside⟩ := sumBracket C O D rep
  have center := inside x y z (boxMem bu) (boxMem bv) rep
  refine ⟨U,V,bu,bv,?_⟩
  intro a b c ua vb h
  have pair := inside a b c ua vb h
  constructor
  · intro uz
    have uH := (sameRow C uv hH).mp (scaleSix C hu ▸ C.trans uz center.2)
    have lL := cancelAdd (Nat.le_trans gap' (Nat.le_trans uH span))
    exact (scaleSix C hl).symm ▸ C.trans ((sameRow C lv hL).mpr lL) pair.1
  · intro zl
    have Ll := (sameRow C hL lv).mp (scaleSix C hl ▸ C.trans center.1 zl)
    have Hu := Nat.le_trans span (Nat.le_trans (Nat.add_le_add_right Ll 6) gap')
    exact (scaleSix C hu).symm ▸ C.trans pair.2 ((sameRow C hH uv).mpr Hu)

private theorem gapRow (C : MarkedOrder G) {a z : S} (gap : C.lt a z) :
    ∃ d i j, i < j ∧ j ≤ d+1 ∧ C.lt a (G.mark d i) ∧ C.lt (G.mark d j) z := by
  obtain ⟨e,m,hm,am,mz⟩ := C.between gap
  obtain ⟨f,n,hn,mn,nz⟩ := C.between mz
  obtain ⟨d,i,j,hi,hj,ei,ej⟩ := commonDenom C e m f n hm hn
  have ij : C.lt (G.mark d i) (G.mark d j) := ei.symm ▸ ej.symm ▸ mn
  exact ⟨d,i,j,Nat.lt_of_not_ge (fun bad => C.incompatible ij ((sameRow C hj hi).mpr bad)),
    hj,ei.symm ▸ am,ej.symm ▸ nz⟩

/-- Positive relative continuity of the calibrated sum relation, without
any source domain, admissibility predicate, join operator or topology of
a putative join graph as an input. -/
theorem continuous_sum (C : MarkedOrder G) (O : OrderLaws C) {x y z : S}
    (rep : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z))
    (W : S → Prop) (out : Box C z W) :
    ∃ U V, Box C x U ∧ Box C y V ∧ ∀ a b c, U a → V b →
      SumRep (sourceCut C a) (sourceCut C b) (sourceCut C c) → W c := by
  induction out with
  | whole => exact ⟨_,_,.whole,.whole,fun _ _ _ _ _ _ => True.intro⟩
  | low a az =>
    obtain ⟨d,i,j,ij,hj,ai,jz⟩ := gapRow C az
    obtain ⟨U,V,bu,bv,near⟩ := control C O d i j ij hj rep
    exact ⟨U,V,bu,bv,fun u v w hu hv h => O.lt_le ai ((near u v w hu hv h).1 (C.weak jz))⟩
  | high a za =>
    obtain ⟨d,i,j,ij,hj,zi,ja⟩ := gapRow C za
    obtain ⟨U,V,bu,bv,near⟩ := control C O d i j ij hj rep
    exact ⟨U,V,bu,bv,fun u v w hu hv h => O.le_lt ((near u v w hu hv h).2 (C.weak zi)) ja⟩
  | meet _ _ ih1 ih2 =>
    obtain ⟨U,V,bu,bv,p⟩ := ih1
    obtain ⟨A,B,ba,bb,q⟩ := ih2
    exact ⟨_,_,.meet bu ba,.meet bv bb,fun u v w hu hv h => ⟨p u v w hu.1 hv.1 h,q u v w hu.2 hv.2 h⟩⟩

end Edition.ContinuousSum

#print axioms Edition.ContinuousSum.lower
#print axioms Edition.ContinuousSum.upper
#print axioms Edition.ContinuousSum.sumBracket
#print axioms Edition.ContinuousSum.continuous_sum
