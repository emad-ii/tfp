set_option genInjectivity false
namespace Edition.OperationalContinuity
universe u v

/-- The order structure of a bounded interval. No density or continuity
of an operation is part of this carrier. -/
structure OrderCore (X : Type u) where
  le : X → X → Prop
  lt : X → X → Prop
  closed : ∀ {x y}, (¬ lt y x) → le x y
  incompatible : ∀ {x y}, lt x y → ¬ le y x
  weak : ∀ {x y}, lt x y → le x y
  ltLe : ∀ {x y z}, lt x y → le y z → lt x z
  leLt : ∀ {x y z}, le x y → lt y z → lt x z

structure Scale (X : Type u) extends OrderCore X where
  bottom : X
  top : X
  least : ∀ x, le bottom x
  greatest : ∀ x, le x top

structure DenseScale (X : Type u) extends OrderCore X where
  between : ∀ {x y}, lt x y → ∃ z, lt x z ∧ lt z y
  locate : ∀ {a b}, lt a b → ∀ c, lt a c ∨ lt c b

variable {X : Type u} {Y : Type v}
variable (D : Scale X) (C : DenseScale Y)

def Monotone (f : X → Y) : Prop :=
  ∀ {a b}, D.le a b → C.le (f a) (f b)

def DenseRangeBetween (f : X → Y) : Prop :=
  ∀ {a b}, C.le (f D.bottom) a → C.lt a b → C.le b (f D.top) →
    ∃ z, C.lt a (f z) ∧ C.lt (f z) b

def DN (P : Prop) : Prop := (P → False) → False

theorem dnBind {P Q : Prop} (h : DN P) (f : P → DN Q) : DN Q :=
  fun nq => h (fun p => f p nq)

theorem dnPure {P : Prop} (p : P) : DN P := fun n => n p

def BelowAt (x a : X) : Prop := a = D.bottom ∨ D.lt a x
def AboveAt (x b : X) : Prop := b = D.top ∨ D.lt x b

/-- A strict output comparison rules out reverse input weak order. Under
the closed order available on the real interval this is double-negated
strict separation, which is enough for stable arithmetic conclusions. -/
theorem dnReflect {f : X → Y} (mon : Monotone D C f) {a b : X}
    (ab : C.lt (f a) (f b)) : DN (D.lt a b) :=
  fun absent => C.incompatible ab (mon (D.closed absent))

theorem dnLowerProbe (f : X → Y) (mon : Monotone D C f) (dense : DenseRangeBetween D C f)
    (x : X) (lo : Y) (valid : C.lt lo (f x)) :
    DN (∃ a, BelowAt D x a ∧ C.lt lo (f a)) := by
  obtain ⟨mid,lm,mx⟩ := C.between valid
  rcases C.locate lm (f D.bottom) with h | h
  · exact dnPure ⟨D.bottom,Or.inl rfl,h⟩
  · obtain ⟨a,found,side⟩ := dense (C.weak h) mx (mon (D.greatest x))
    exact dnBind (dnReflect D C mon side)
      (fun left => dnPure ⟨a,Or.inr left,C.ltLe lm (C.weak found)⟩)

theorem dnUpperProbe (f : X → Y) (mon : Monotone D C f) (dense : DenseRangeBetween D C f)
    (x : X) (hi : Y) (valid : C.lt (f x) hi) :
    DN (∃ b, AboveAt D x b ∧ C.lt (f b) hi) := by
  obtain ⟨mid,xm,mh⟩ := C.between valid
  rcases C.locate mh (f D.top) with h | h
  · obtain ⟨b,left,right⟩ := dense (mon (D.least x)) xm (C.weak h)
    exact dnBind (dnReflect D C mon left)
      (fun side => dnPure ⟨b,Or.inr side,C.leLt (C.weak right) mh⟩)
  · exact dnPure ⟨D.top,Or.inl rfl,h⟩

/-- The paper's successive rectangle bound, with the constructive strength
of its witness stated explicitly. Both endpoint branches use the endpoint
itself rather than demanding a point outside the original interval. -/
theorem dnJointRectangle (f : X → X → Y)
    (monL : ∀ y, Monotone D C (fun x => f x y))
    (monR : ∀ x, Monotone D C (f x))
    (denseL : ∀ y, DenseRangeBetween D C (fun x => f x y))
    (denseR : ∀ x, DenseRangeBetween D C (f x))
    (x y : X) (lo hi : Y) (under : C.lt lo (f x y)) (over : C.lt (f x y) hi) :
    DN (∃ a b c d, BelowAt D x a ∧ AboveAt D x b ∧ BelowAt D y c ∧ AboveAt D y d ∧
      ∀ p q, D.le a p → D.le p b → D.le c q → D.le q d →
        C.lt lo (f p q) ∧ C.lt (f p q) hi) := by
  apply dnBind (dnLowerProbe D C _ (monL y) (denseL y) x lo under)
  intro left
  obtain ⟨a,aa,av⟩ := left
  apply dnBind (dnUpperProbe D C _ (monL y) (denseL y) x hi over)
  intro right
  obtain ⟨b,bb,bv⟩ := right
  apply dnBind (dnLowerProbe D C _ (monR a) (denseR a) y lo av)
  intro down
  obtain ⟨c,cc,cv⟩ := down
  apply dnBind (dnUpperProbe D C _ (monR b) (denseR b) y hi bv)
  intro up
  obtain ⟨d,dd,dv⟩ := up
  apply dnPure
  refine ⟨a,b,c,d,aa,bb,cc,dd,?_⟩
  intro p q ap pb cq qd
  exact ⟨C.ltLe (C.ltLe cv (monR a cq)) (monL q ap),
    C.leLt (monL q pb) (C.leLt (monR b qd) dv)⟩

/-- Stable conclusions can consume the negative form of a local
approximating witness without selecting an input comparison. -/
theorem stableUse {P Q : Prop} (stable : DN Q → Q) (h : DN P)
    (out : P → Q) : Q :=
  stable (dnBind h (fun p => dnPure (out p)))

end Edition.OperationalContinuity
#print axioms Edition.OperationalContinuity.dnReflect
#print axioms Edition.OperationalContinuity.dnLowerProbe
#print axioms Edition.OperationalContinuity.dnUpperProbe
#print axioms Edition.OperationalContinuity.dnJointRectangle
#print axioms Edition.OperationalContinuity.stableUse
