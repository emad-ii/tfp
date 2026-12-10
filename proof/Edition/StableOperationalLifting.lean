import Edition.Probability
import Edition.OperationalContinuity
set_option genInjectivity false
namespace Edition.OperationalContinuity
open Edition.Probability (Neighborhoods)
universe u v
variable {X : Type u} {Y : Type v}
def NearWithin (N : Neighborhoods X) (M : Neighborhoods Y)
    (f : X → Y) : Prop :=
  ∀ x U, M.near (f x) U → DN (∃ V, N.near x V ∧ ∀ p, V p → U (f p))

/-- Interpret the derived rectangles in the ordinary interval topologies.
The two basis clauses describe those topologies; neither asserts
continuity of the input operation. -/
theorem rectanglesGiveNearWithin (D : Scale X) (C : DenseScale Y)
    (N : Neighborhoods (X × X)) (M : Neighborhoods Y)
    (outBasis : ∀ y U, M.near y U → ∃ lo hi, C.lt lo y ∧ C.lt y hi ∧
      ∀ z, C.lt lo z → C.lt z hi → U z)
    (inBasis : ∀ x y a b c d, BelowAt D x a → AboveAt D x b →
      BelowAt D y c → AboveAt D y d →
      N.near (x,y) (fun t => D.le a t.1 ∧ D.le t.1 b ∧ D.le c t.2 ∧ D.le t.2 d))
    (f : X → X → Y)
    (monL : ∀ y, Monotone D C (fun x => f x y))
    (monR : ∀ x, Monotone D C (f x))
    (denseL : ∀ y, DenseRangeBetween D C (fun x => f x y))
    (denseR : ∀ x, DenseRangeBetween D C (f x)) :
    NearWithin N M (fun p => f p.1 p.2) := by
  intro p U near
  obtain ⟨lo,hi,under,over,inside⟩ := outBasis _ U near
  apply dnBind (dnJointRectangle D C f monL monR denseL denseR p.1 p.2 lo hi under over)
  intro witness
  obtain ⟨a,b,c,d,la,ub,lc,ud,squeezed⟩ := witness
  apply dnPure
  refine ⟨_,inBasis p.1 p.2 a b c d la ub lc ud,?_⟩
  intro t r
  have h := squeezed t.1 t.2 r.1 r.2.1 r.2.2.1 r.2.2.2
  exact inside _ h.1 h.2

/-- A positive violation is separated by an output neighborhood. If dense
observations never violate the law, that violation is impossible everywhere.
No general stability of all predicates is assumed. -/
theorem liftNoViolation (N : Neighborhoods X) (M : Neighborhoods Y)
    (f : X → Y) (seen : X → Prop) (allowed violation : Y → Prop)
    (dense : ∀ x V, N.near x V → ∃ p, seen p ∧ V p)
    (fit : ∀ p, seen p → allowed (f p))
    (control : NearWithin N M f)
    (openViolation : ∀ y, violation y →
      ∃ U, M.near y U ∧ ∀ t, U t → allowed t → False) :
    ∀ x, ¬ violation (f x) := by
  intro x bad
  obtain ⟨U,near,disjoint⟩ := openViolation _ bad
  apply control x U near
  intro obtained
  obtain ⟨V,nearV,inside⟩ := obtained
  obtain ⟨p,observed,point⟩ := dense x V nearV
  exact disjoint _ (inside _ point) (fit _ observed)

theorem liftStableLaw (N : Neighborhoods X) (M : Neighborhoods Y)
    (f : X → Y) (seen : X → Prop) (allowed violation : Y → Prop)
    (dense : ∀ x V, N.near x V → ∃ p, seen p ∧ V p)
    (fit : ∀ p, seen p → allowed (f p))
    (control : NearWithin N M f)
    (openViolation : ∀ y, violation y →
      ∃ U, M.near y U ∧ ∀ t, U t → allowed t → False)
    (completeViolation : ∀ y, (¬ violation y) → allowed y) :
    ∀ x, allowed (f x) :=
  fun x => completeViolation _ (liftNoViolation N M f seen allowed violation dense fit control openViolation x)

end Edition.OperationalContinuity
#print axioms Edition.OperationalContinuity.rectanglesGiveNearWithin
#print axioms Edition.OperationalContinuity.liftNoViolation
#print axioms Edition.OperationalContinuity.liftStableLaw
