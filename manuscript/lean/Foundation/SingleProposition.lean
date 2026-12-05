import Foundation.Existence

/-! # One proposition, three local replacements

MU says that a consistent inference exists. It is not a package of
equality, quotient and choice principles. These lemmas use only the
operations needed for ordinary finite determination. -/

namespace Foundation.SingleProposition

/-- One instance of MU is witnessed by the explicit identity inference. -/
theorem identity_mu : MU (fun _ : Unit => True) (fun a b => a = b) :=
  ⟨(), (), True.intro, rfl⟩

/-- In a setting that already supplies a witness of MU, adding MU as a
premise cannot yield a new proposition in the same background logic. -/
theorem discharge_mu {L : Type} {C V} (w : @MU L C V) (P : Prop) :
    (MU C V → P) ↔ P :=
  ⟨fun f => f w, fun p _ => p⟩

/-- In particular, a universal argument from bare MU would already prove
its conclusion on the tiny identity practice. -/
theorem bare_mu_adds_no_strength (P : Prop) :
    ((∀ (L : Type) (C : L → Prop) (V : L → L → Prop), MU C V → P)) ↔ P :=
  ⟨fun f => f Unit (fun _ => True) (fun a b => a = b) identity_mu,
   fun p _ _ _ _ => p⟩

section Propositions

/-- Substitute equivalent tests in a conjunction without identifying
their proposition types. -/
theorem and_congr_iff {P Q R S : Prop} (h : P ↔ Q) (k : R ↔ S) :
    (P ∧ R) ↔ (Q ∧ S) :=
  ⟨fun ⟨p,r⟩ => ⟨h.mp p,k.mp r⟩, fun ⟨q,s⟩ => ⟨h.mpr q,k.mpr s⟩⟩

/-- The full answer can be stated by pointwise equivalence of admissibility
tests; it does not need equality of predicates or function extensionality. -/
theorem report_unchanged {A : Type} {P Q : A → Prop} (h : ∀ x, P x ↔ Q x)
    {R : A → Prop} : (∀ x, R x ↔ P x) ↔ (∀ x, R x ↔ Q x) :=
  ⟨fun f x => (f x).trans (h x), fun f x => (f x).trans (h x).symm⟩
end Propositions

section Quotients

/-- The same-readout relation is enough: all data used by the downstream
answer are constant on its equivalence classes. No quotient equality. -/
theorem determined_iff_fibre_constant
    {X G A : Type} (q : X → G) (a : X → A) :
    (∀ x y, q x = q y → a x = a y) ↔
    (∀ x g, q x = g → ∀ y, q y = g → a x = a y) :=
  ⟨fun h x _ hx y hy => h x y (hx.trans hy.symm), fun h x y e => h x (q y) e y rfl⟩

/-- Form the answer at a readout relationally rather than selecting a
representative. On an attained readout, a constant fibre gives exactly
one answer. -/
theorem attained_unique_answer
    {X G A : Type} (q : X → G) (a : X → A)
    (constant : ∀ x y, q x = q y → a x = a y) (x : X) :
    ∀ z, (∃ y, q y = q x ∧ a y = z) ↔ z = a x :=
  fun _z => ⟨fun ⟨y, hq, ha⟩ => ha.symm.trans (constant y x hq),
    fun eq => ⟨x, rfl, eq.symm⟩⟩
end Quotients

section Choice

/-- Explicit finite search. Its only inputs are a list and an executable
test. A positive result carries the proof it passed the test. -/
def search {A : Type} (P : A → Prop) [DecidablePred P] :
    List A → Option {x // P x}
  | [] => none
  | x :: xs => if hx : P x then some ⟨x, hx⟩ else search P xs

/-- If a witnessed candidate belongs to the list, the search returns a
verified answer. No extraction of arbitrary inhabitants from Prop. -/
theorem search_complete {A : Type} (P : A → Prop) [DecidablePred P]
    {x : A} (hx : P x) :
    ∀ xs : List A, x ∈ xs → ∃ w, search P xs = some w
  := by
  intro xs
  induction xs with
  | nil =>
    intro hm
    exact nomatch hm
  | cons y ys ih =>
    intro hm
    change ∃ w, (if hy : P y then some ⟨y,hy⟩ else search P ys) = some w
    by_cases hy : P y
    · rw [dite_eq_left hy]
      exact ⟨⟨y,hy⟩,rfl⟩
    · rw [dite_eq_right hy]
      cases hm with
      | head => exact (hy hx).elim
      | tail _ h => exact ih h
end Choice

#print axioms identity_mu
#print axioms discharge_mu
#print axioms bare_mu_adds_no_strength
#print axioms and_congr_iff
#print axioms report_unchanged
#print axioms determined_iff_fibre_constant
#print axioms attained_unique_answer
#print axioms search
#print axioms search_complete
end Foundation.SingleProposition
