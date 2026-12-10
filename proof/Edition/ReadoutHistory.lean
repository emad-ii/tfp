import Edition.ArithmeticProduct
import Edition.SumCancellation
set_option genInjectivity false

namespace Edition.OperationalProduct
open Probability
open OperationalJoin (OrderLaws PartialLaws SumRep)
open OperationalReadout (Events Raw)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

include C O J in
theorem inputBelowSum {x y z : S} (h : G.join x y z) : C.le x z := by
  apply C.closedOrder
  intro reversal
  obtain ⟨d,i,checked,zi,ix⟩ := C.between reversal
  have bound := (OperationalJoin.result_lub C O J h z).mp (C.refl z)
  have below := bound d i 0 ⟨checked,C.weak ix⟩
    ⟨Nat.zero_le _,(G.first d).symm ▸ C.bottom_le y⟩
  exact C.incompatible zi below

include C O J in
theorem readingMonotone (c : K) {a b : E} (ab : B.below a b) : C.le (R.read c a) (R.read c b) := by
  obtain ⟨r,dis,e⟩ := B.decompose ab
  exact e ▸ inputBelowSum C O J (R.disjointRead c a r dis)

include C O J in
theorem nullReading (c : K) (a b : E) (h : R.read c a = G.bottom) :
    R.read c (B.meet a b) = G.bottom := by
  have below := readingMonotone C O J R c (B.meetBelow a b)
  rw [h] at below
  exact C.antisymm below (C.bottom_le _)

include C O J in
theorem complementSum (c : K) (a : E) :
    SumRep (sourceCut C (R.read c a)) (sourceCut C (R.read c (B.complement a))) (sourceCut C G.top) := by
  have joined := R.disjointRead c a (B.complement a) (B.disjointComplement a)
  rw [B.unionComplement,R.topRead] at joined
  exact OperationalJoin.graph_sum C O J joined

/-- An executable description need not select from Prop. This syntax keeps
each refining context and its measured positivity proof. Both branches of
a disjoint sum use that very same context. The null branch never constructs
a conditional on its event. -/
inductive History : K → E → Type (max u v w) where
  | atom (c : K) (a : E) : History c a
  | certain (c : K) : History c B.top
  | either {c : K} {a b : E} (dis : B.disjoint a b) :
    History c a → History c b → History c (B.union a b)
  | negative {c : K} {a : E} :
    History c a → History c (B.complement a)
  | union {c : K} {a b : E} :
    History c a → History c b → History c (B.meet a b) → History c (B.union a b)
  | followed {c : K} {a b : E} (positive : R.read c a ≠ G.bottom) :
    History c a → History (R.after c a positive) b → History c (B.meet a b)
  | null {c : K} {a : E} (b : E) (zero : R.read c a = G.bottom) :
    History c a → History c (B.meet a b)

/-- Scalar values at intermediate nodes are witnesses. An internal product
or sum is tested solely by rational comparisons on its immediate children.
Only atomic leaves consult the primitive event reading. -/
def Evaluates : {c : K} → {a : E} → History R c a → S → Prop
  | _, _, .atom c a, s => SameCut (sourceCut C s) (sourceCut C (R.read c a))
  | _, _, .certain _, s => s = G.top
  | _, _, .either _ t u, s => ∃ x y, Evaluates t x ∧ Evaluates u y ∧
      SumRep (sourceCut C x) (sourceCut C y) (sourceCut C s)
  | _, _, .negative t, s => ∃ x, Evaluates t x ∧
      SumRep (sourceCut C x) (sourceCut C s) (sourceCut C G.top)
  | _, _, .union t u m, s => ∃ x y j r, Evaluates t x ∧ Evaluates u y ∧ Evaluates m j ∧
      SumRep (sourceCut C j) (sourceCut C r) (sourceCut C y) ∧
      SumRep (sourceCut C x) (sourceCut C r) (sourceCut C s)
  | _, _, .followed _ t u, s => ∃ x y, Evaluates t x ∧ Evaluates u y ∧
      ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C s)
  | _, _, .null _ _ t, s => Evaluates t G.bottom ∧ s = G.bottom

include C O J in
/-- A single compositional equivalence on arbitrary observation histories.
The rational-table argument is discharged in the full operational capstone. -/
theorem historyOfTable (F : Sections C O f) (table : RationalProducts G f)
    {c : K} {a : E} (h : History R c a) (s : S) : Evaluates C R h s ↔ s = R.read c a := by
  induction h generalizing s with
  | atom c a =>
    exact ⟨fun h => C.antisymm ((sourceCut_order C _ _).mp h.1) ((sourceCut_order C _ _).mp h.2),
      fun eq => eq ▸ ⟨cutLE_refl _,cutLE_refl _⟩⟩
  | certain c =>
    change s = G.top ↔ s = R.read c B.top
    rw [R.topRead]
  | @either c a b dis t u it iu =>
    constructor
    · rintro ⟨x,y,hx,hy,out⟩
      have xeq := (it x).mp hx
      have yeq := (iu y).mp hy
      rw [xeq,yeq] at out
      exact OperationalJoin.functional C O J ((OperationalJoin.graph_iff C O J _ _ _).mpr out)
        (R.disjointRead c a b dis)
    · rintro rfl
      exact ⟨_,_,(it _).mpr rfl,(iu _).mpr rfl,OperationalJoin.graph_sum C O J (R.disjointRead c a b dis)⟩
  | @negative c a t it =>
    have actual := complementSum C O J R c a
    constructor
    · rintro ⟨x,hx,hs⟩
      have xe := (it x).mp hx
      rw [xe] at hs
      exact SumCancellation.cancel_left C O J ((OperationalJoin.graph_iff C O J _ _ _).mpr hs)
        ((OperationalJoin.graph_iff C O J _ _ _).mpr actual)
    · rintro rfl
      exact ⟨_,(it _).mpr rfl,actual⟩
  | @union c a b t u m it iu im =>
    obtain ⟨v,dm,eb,da,eu⟩ := B.decomposeUnion a b
    have v1 := R.disjointRead c _ _ dm
    have v2 := R.disjointRead c _ _ da
    rw [eb] at v1
    rw [eu] at v2
    constructor
    · rintro ⟨x,y,j,r,hx,hy,hj,h1,h2⟩
      have xe := (it x).mp hx
      have ye := (iu y).mp hy
      have je := (im j).mp hj
      rw [je,ye] at h1
      have re := SumCancellation.cancel_left C O J ((OperationalJoin.graph_iff C O J _ _ _).mpr h1) v1
      rw [xe,re] at h2
      exact OperationalJoin.functional C O J ((OperationalJoin.graph_iff C O J _ _ _).mpr h2) v2
    · rintro rfl
      exact ⟨_,_,_,_,(it _).mpr rfl,(iu _).mpr rfl,(im _).mpr rfl,
        OperationalJoin.graph_sum C O J v1, OperationalJoin.graph_sum C O J v2⟩
  | @followed c a b positive t u it iu =>
    constructor
    · rintro ⟨x,y,hx,hy,out⟩
      have xeq := (it x).mp hx
      have yeq := (iu y).mp hy
      rw [xeq,yeq] at out
      exact ((productOnly C O F table _ _ _).mp out).trans (R.meetRead c a b positive).symm
    · rintro rfl
      exact ⟨_,_,(it _).mpr rfl,(iu _).mpr rfl,
        (productOnly C O F table _ _ _).mpr (R.meetRead c a b positive)⟩
  | @null c a b zero t it =>
    have e := nullReading C O J R c a b zero
    exact ⟨fun h => h.2.trans e.symm,fun eq => ⟨(it _).mpr zero.symm,eq.trans e⟩⟩

end Edition.OperationalProduct
