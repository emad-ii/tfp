import Foundation.SingleProposition

/-! Reusable operations for determination. These are restricted theorems
with checked hypotheses, not replacements for Lean's unrestricted axioms. -/
namespace Foundation

namespace MUProp

/-- Equivalent tests give the same full answer, point by point. -/
theorem transport {A : Type} {P Q R : A → Prop} (h : ∀ a, P a ↔ Q a) :
    (∀ a, R a ↔ P a) ↔ ∀ a, R a ↔ Q a :=
  SingleProposition.report_unchanged h

end MUProp

namespace MUQuot

/-- A sound readout never identifies cases with different answers.
The output equality is in the answer type, not in an assumed quotient. -/
theorem sound {X G A : Type} {q : X → G} {a : X → A}
    (h : ∀ x y, q x = q y → a x = a y) (x y : X) (e : q x = q y) :
    a x = a y := h x y e

theorem unique_answer {X G A : Type} (q : X → G) (a : X → A)
    (h : ∀ x y, q x = q y → a x = a y) (x : X) :
    ∀ z, (∃ y, q y = q x ∧ a y = z) ↔ z = a x :=
  SingleProposition.attained_unique_answer q a (sound h) x

end MUQuot

namespace MUChoice

/-- When a witness is unique, every successful procedure returns it. -/
theorem agree_when_unique {A : Type} {P : A → Prop}
    (unique : ∀ a b, P a → P b → a = b) (a b : {x // P x}) :
    a = b :=
  Subtype.ext (unique a.val b.val a.property b.property)

/-- Finite search uses the enumeration. When two witnesses pass the same
test, existence alone does not identify which result to return. -/
theorem order_can_change_witness :
    SingleProposition.search (fun _ : Bool => True) [false, true] =
      some ⟨false, True.intro⟩ ∧
    SingleProposition.search (fun _ : Bool => True) [true, false] =
      some ⟨true, True.intro⟩ := ⟨rfl, rfl⟩

end MUChoice

/-- The local analogue of propositional extensionality: equivalent tests
are interchangeable in reports. The conclusion is equivalence, not equality
in Lean's sort of propositions. -/
theorem muPropext {A : Type} {P Q R : A → Prop} (h : ∀ a, P a ↔ Q a) :
    (∀ a, R a ↔ P a) ↔ ∀ a, R a ↔ Q a :=
  MUProp.transport h

namespace MUClassical

/-- A witness can be selected by an explicit finite search when the domain
is enumerated and the test is decidable. No arbitrary extraction from Prop. -/
def choice {A : Type} (P : A → Prop) [DecidablePred P] :
    List A → Option {a // P a} :=
  SingleProposition.search P

theorem choice_finds_witness {A : Type} (P : A → Prop) [DecidablePred P]
    {x : A} (hx : P x) (xs : List A) (hm : x ∈ xs) :
    ∃ w, choice P xs = some w :=
  SingleProposition.search_complete P hx xs hm
end MUClassical

#print axioms muPropext
#print axioms MUClassical.choice
#print axioms MUClassical.choice_finds_witness
#print axioms MUProp.transport
#print axioms MUQuot.sound
#print axioms MUQuot.unique_answer
#print axioms MUChoice.agree_when_unique
#print axioms MUChoice.order_can_change_witness
end Foundation
