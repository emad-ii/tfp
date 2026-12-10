import Edition.OperationalContinuity
set_option genInjectivity false

namespace Edition.PositiveSection
open OperationalContinuity
universe u v w
variable {X : Type u} {Y : Type v} {M : Type w}
variable (D : Scale X) (C : DenseScale Y)

/-- Positive strictness in the reverse direction, on a single section. -/
def Reflect (f : X → Y) : Prop :=
  ∀ {x y}, C.lt (f x) (f y) → D.lt x y

/-- An output window can be witnessed at an explicitly marked input. -/
def MarkedRange (mark : M → X) (f : X → Y) : Prop :=
  ∀ {a b}, C.le (f D.bottom) a → C.lt a b → C.le b (f D.top) →
    ∃ i, C.lt a (f (mark i)) ∧ C.lt (f (mark i)) b

theorem weakReflect {f : X → Y} (mon : Monotone D C f) {x y}
    (gap : C.lt (f x) (f y)) : D.le x y :=
  D.closed fun rev => C.incompatible gap (mon (D.weak rev))

theorem reflectOfMarkedRange {f : X → Y} (mon : Monotone D C f) (mark : M → X)
    (compare : ∀ i j, D.le (mark j) (mark i) ∨ D.lt (mark i) (mark j))
    (dense : MarkedRange D C mark f) : Reflect D C f := by
  intro x y gap
  obtain ⟨m,xm,my⟩ := C.between gap
  obtain ⟨i,xi,im⟩ := dense (mon (D.least x)) xm (C.weak (C.ltLe my (mon (D.greatest y))))
  obtain ⟨j,mj,jy⟩ := dense (C.weak (C.leLt (mon (D.least x)) xm)) my (mon (D.greatest y))
  have ij := C.ltLe im (C.weak mj)
  rcases compare i j with bad | good
  · exact False.elim (C.incompatible ij (mon bad))
  · exact D.leLt (weakReflect D C mon xi) (D.ltLe good (weakReflect D C mon jy))

theorem denseOfMarkedRange {mark : M → X} {f : X → Y} (h : MarkedRange D C mark f) :
    DenseRangeBetween D C f := by
  intro a b amin ab bmax
  obtain ⟨i,hi⟩ := h amin ab bmax
  exact ⟨mark i,hi⟩

def Lower (f : X → Y) : Prop := ∀ x lo, C.lt lo (f x) →
  ∃ a, BelowAt D x a ∧ C.lt lo (f a)
def Upper (f : X → Y) : Prop := ∀ x hi, C.lt (f x) hi →
  ∃ b, AboveAt D x b ∧ C.lt (f b) hi

theorem probesOfReflect {f : X → Y} (mon : Monotone D C f) (dense : DenseRangeBetween D C f)
    (ref : Reflect D C f) : Lower D C f ∧ Upper D C f := by
  constructor
  · intro x lo under
    obtain ⟨mid,lm,mx⟩ := C.between under
    rcases C.locate lm (f D.bottom) with h | h
    · exact ⟨D.bottom,Or.inl rfl,h⟩
    · obtain ⟨a,ma,ax⟩ := dense (C.weak h) mx (mon (D.greatest x))
      exact ⟨a,Or.inr (ref ax), C.ltLe lm (C.weak ma)⟩
  · intro x hi over
    obtain ⟨mid,xm,mh⟩ := C.between over
    rcases C.locate mh (f D.top) with h | h
    · obtain ⟨b,xb,bm⟩ := dense (mon (D.least x)) xm (C.weak h)
      exact ⟨b,Or.inr (ref xb),C.leLt (C.weak bm) mh⟩
    · exact ⟨D.top,Or.inl rfl,h⟩

theorem reflectOfUpper {f : X → Y} (mon : Monotone D C f) (upper : Upper D C f) :
    Reflect D C f := by
  intro x y gap
  obtain ⟨mid,xm,my⟩ := C.between gap
  obtain ⟨b,side,bm⟩ := upper x mid xm
  have byGap := C.ltLe bm (C.weak my)
  rcases side with e | xb
  · exact False.elim (C.incompatible byGap (by cases e; exact mon (D.greatest y)))
  · exact D.ltLe xb (weakReflect D C mon byGap)

theorem probes_iff_reflect {f : X → Y} (mon : Monotone D C f) (dense : DenseRangeBetween D C f) :
    (Lower D C f ∧ Upper D C f) ↔ Reflect D C f :=
  ⟨fun h => reflectOfUpper D C mon h.2,probesOfReflect D C mon dense⟩

theorem jointRectangle (f : X → X → Y)
    (monL : ∀ y, Monotone D C (fun x => f x y)) (monR : ∀ x, Monotone D C (f x))
    (probesL : ∀ y, Lower D C (fun x => f x y) ∧ Upper D C (fun x => f x y))
    (probesR : ∀ x, Lower D C (f x) ∧ Upper D C (f x))
    (x y : X) (lo hi : Y) (under : C.lt lo (f x y)) (over : C.lt (f x y) hi) :
    ∃ a b c d, BelowAt D x a ∧ AboveAt D x b ∧ BelowAt D y c ∧ AboveAt D y d ∧
      ∀ p q, D.le a p → D.le p b → D.le c q → D.le q d →
        C.lt lo (f p q) ∧ C.lt (f p q) hi := by
  obtain ⟨a,aa,av⟩ := (probesL y).1 x lo under
  obtain ⟨b,bb,bv⟩ := (probesL y).2 x hi over
  obtain ⟨c,cc,cv⟩ := (probesR a).1 y lo av
  obtain ⟨d,dd,dv⟩ := (probesR b).2 y hi bv
  refine ⟨a,b,c,d,aa,bb,cc,dd,?_⟩
  intro p q ap pb cq qd
  exact ⟨C.ltLe (C.ltLe cv (monR a cq)) (monL q ap),
    C.leLt (monL q pb) (C.leLt (monR b qd) dv)⟩

end Edition.PositiveSection

#print axioms Edition.PositiveSection.Reflect
#print axioms Edition.PositiveSection.MarkedRange
#print axioms Edition.PositiveSection.weakReflect
#print axioms Edition.PositiveSection.reflectOfMarkedRange
#print axioms Edition.PositiveSection.denseOfMarkedRange
#print axioms Edition.PositiveSection.Lower
#print axioms Edition.PositiveSection.Upper
#print axioms Edition.PositiveSection.probesOfReflect
#print axioms Edition.PositiveSection.reflectOfUpper
#print axioms Edition.PositiveSection.probes_iff_reflect
#print axioms Edition.PositiveSection.jointRectangle
