import Edition.WeakPresented
import Edition.OriginalHistory
set_option genInjectivity false

namespace Edition.WeakObservations
open Probability OperationalProduct OperationalContinuity
open OperationalJoin (OrderLaws PartialLaws)
open OperationalReadout (Events Raw)
open PresentedJoin (Presentation hullOrder hullLaws hullPartial liftedReader)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)

theorem productUpper_flip {a b : LocatedUnitCut} {k v} (h : ProductUpper a b k v) :
    ProductUpper b a k v := by
  intro e j d i bj ai
  rw [Nat.mul_comm j i,Nat.mul_comm (e+1) (d+1)]
  exact h d i e j ai bj

theorem productRep_flip {a b c : LocatedUnitCut} (h : ProductRep a b c) : ProductRep b a c :=
  fun k v hv => (h k v hv).trans ⟨productUpper_flip,productUpper_flip⟩

include O J in
/-- Every section that maps actual joins and maps a single tick to a value
at most a tick attains each strict intermediate window at a finite mark.
The scan uses a denominator determined by two internal output probes. -/
theorem section_mark_hit (g : S → S)
    (maps : ∀ {x y r}, G.join x y r → G.join (g x) (g y) (g r))
    (tick : ∀ d, C.le (g (G.mark d 1)) (G.mark d 1)) {a b : S}
    (low : C.le (g G.bottom) a) (ab : C.lt a b) (high : C.le b (g G.top)) :
    ∃ d n, n ≤ d+1 ∧ C.lt a (g (G.mark d n)) ∧ C.lt (g (G.mark d n)) b := by
  obtain ⟨e,k,hk,ak,kb⟩ := C.between ab
  obtain ⟨u,t,ht,kt,tb⟩ := C.between kb
  obtain ⟨d,i,j,hi,hj,ei,ej⟩ := commonDenom C e k u t hk ht
  have ai : C.lt a (G.mark d i) := ei.symm ▸ ak
  have jb : C.lt (G.mark d j) b := ej.symm ▸ tb
  have ijgap : C.lt (G.mark d i) (G.mark d j) := ei.symm ▸ ej.symm ▸ kt
  have ij : i < j := Nat.lt_of_not_ge (fun back => C.incompatible ijgap
    ((C.markedOrder _ _ _ _ hj hi).mpr (Nat.mul_le_mul_right _ back)))
  have fits : i+1 ≤ d+1 := Nat.le_trans ij hj
  have nextToJ : C.le (G.mark d (i+1)) (G.mark d j) :=
    (C.markedOrder _ _ _ _ fits hj).mpr (Nat.mul_le_mul_right _ ij)
  let Hit := ∃ n, n ≤ d+1 ∧ C.lt a (g (G.mark d n)) ∧ C.lt (g (G.mark d n)) b
  have scan (n : Nat) (hn : n≤d+1) : Hit ∨ C.le (g (G.mark d n)) (G.mark d i) := by
    induction n with
    | zero =>
      right
      rw [G.first]
      exact C.trans low (C.weak ai)
    | succ n ih =>
      rcases ih (Nat.le_trans (Nat.le_succ _) hn) with found | below
      · exact Or.inl found
      · have increment := maps (G.step d n hn)
        have step := G.step d i fits
        have next : C.le (g (G.mark d (n+1))) (G.mark d (i+1)) := by
          apply (OperationalJoin.result_lub C O J increment _).mpr
          intro k p q h1 h2
          exact (OperationalJoin.result_lub C O J step _).mp (C.refl _) k p q
            ⟨h1.1,C.trans h1.2 below⟩ ⟨h2.1,C.trans h2.2 (tick d)⟩
        rcases (denseInterval C O).locate ai (g (G.mark d (n+1))) with inWindow | under
        · exact Or.inl ⟨n+1,hn,inWindow,O.le_lt (C.trans next nextToJ) jb⟩
        · exact Or.inr (C.weak under)
  rcases scan (d+1) (Nat.le_refl _) with found | lowEnd
  · obtain ⟨n,hn,l,h⟩ := found
    exact ⟨d,n,hn,l,h⟩
  · rw [G.last] at lowEnd
    exact False.elim (C.incompatible (O.lt_le ijgap (C.weak jb)) (C.trans high lowEnd))

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)
include J

theorem commutes (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
    (x y : S) : f x y = f y x :=
  (product_iff C O R J F D y x _).mp (productRep_flip ((product_iff C O R J F D x y _).mpr rfl))

theorem right_mark_hit (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
    (z : S) {a b : S} (low : C.le (f z G.bottom) a) (gap : C.lt a b) (high : C.le b (f z G.top)) :
    ∃ d n, n ≤ d+1 ∧ C.lt a (f z (G.mark d n)) ∧ C.lt (f z (G.mark d n)) b := by
  apply section_mark_hit C O J (f z) (distributes C O R J F D z) _ low gap high
  intro d
  have bound : C.le (f z (G.mark d 1)) (f G.top (G.mark d 1)) := F.leftMono (G.mark d 1) (pointBelowTop C z)
  rw [commutes C O J R F D G.top (G.mark d 1),rightUnit C O R F D] at bound
  exact bound

theorem left_mark_hit (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
    (z : S) {a b : S} (low : C.le (f G.bottom z) a) (gap : C.lt a b) (high : C.le b (f G.top z)) :
    ∃ d n, n ≤ d+1 ∧ C.lt a (f (G.mark d n) z) ∧ C.lt (f (G.mark d n) z) b := by
  rw [commutes C O J R F D G.bottom z] at low
  rw [commutes C O J R F D G.top z] at high
  obtain ⟨d,n,hn,l,h⟩ := right_mark_hit C O J R F D z low gap high
  rw [commutes C O J R F D z (G.mark d n)] at l h
  exact ⟨d,n,hn,l,h⟩

/-- Strong D2 follows for this calibrated operation, without selecting
positive joint D3 windows. -/
theorem recoveredSections (F : WeakObservations.Sections C O f)
    (D : WeakObservations.JointReadings R (topology C O)) : OperationalProduct.Sections C O f := by
  refine ⟨F.leftMono,F.rightMono,?_,?_⟩
  · intro y a b low gap high
    obtain ⟨d,n,_,l,h⟩ := left_mark_hit C O J R F D y low gap high
    exact ⟨G.mark d n,l,h⟩
  · intro z a b low gap high
    obtain ⟨d,n,_,l,h⟩ := right_mark_hit C O J R F D z low gap high
    exact ⟨G.mark d n,l,h⟩

theorem exact_history (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
    {c : K} {a : E} (history : History R c a) (s : S) : Evaluates C R history s ↔ s = R.read c a :=
  historyOfTable C O J R (recoveredSections C O J R F D) (table C O R J F D) history s

omit J
variable (P : Presentation C)
include P

theorem original_history (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
    {c : K} {a : E} (history : History R c a) (s : S) : Evaluates C R history s ↔ s = R.read c a :=
  (PresentedJoin.sameEvaluation C P R history s).trans
    (exact_history (hullOrder C P) (hullLaws C O P) (hullPartial C O P) (liftedReader C P R)
      (hullSections C O P F) (hullJoint C O P R D) _ s)

theorem original_history_from_closure
    (ml : ∀ y, Monotone (interval C O) (denseInterval C O) (fun x => f x y))
    (mr : ∀ x, Monotone (interval C O) (denseInterval C O) (f x))
    (dl : ∀ y, ClosureRange C O (fun x => f x y)) (dr : ∀ x, ClosureRange C O (f x))
    (joint : NestedClosure C O R) {c : K} {a : E} (history : History R c a) (s : S) :
    Evaluates C R history s ↔ s = R.read c a :=
  original_history C O R P
    ⟨ml,mr,fun y => weakRangeOfClosure C O (dl y),fun x => weakRangeOfClosure C O (dr x)⟩
    ((nestedClosure_iff C O R).mp joint) history s

end Edition.WeakObservations

#print axioms Edition.WeakObservations.productUpper_flip
#print axioms Edition.WeakObservations.productRep_flip
#print axioms Edition.WeakObservations.section_mark_hit
#print axioms Edition.WeakObservations.commutes
#print axioms Edition.WeakObservations.right_mark_hit
#print axioms Edition.WeakObservations.left_mark_hit
#print axioms Edition.WeakObservations.recoveredSections
#print axioms Edition.WeakObservations.exact_history
#print axioms Edition.WeakObservations.original_history
#print axioms Edition.WeakObservations.original_history_from_closure
