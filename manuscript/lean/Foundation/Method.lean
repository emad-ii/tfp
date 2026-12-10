import Foundation.Existence
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs

/-! A fixed inference problem, its admissible candidates, and its external
extensional answer. A sequent calculus, an object-level encoding of the
answer, or a decision procedure can each be additional data. -/

namespace Foundation.Method

universe u v w

/-- Def. 3.1. A proposed candidate submits a sentence for the question and
has a report in the requested output type. All output identifications are
declared by the problem. Premise sets suit this instance of the schema. -/
structure Problem where
  Language : Type u
  Candidate : Type v
  Output : Type w
  constraints : Set Language
  consequence : Set Language → Language → Prop
  question : Candidate → Language
  report : Candidate → Output
  same : Setoid Output

namespace Problem

def Feasible (P : Problem) (h : P.Candidate) : Prop := P.consequence P.constraints (P.question h)

def answerClass (P : Problem) (h : P.Candidate) : Quotient P.same :=
  Quotient.mk P.same (P.report h)

/-- Keep the candidate equivalence explicitly, including before any quotient. -/
def candidateSetoid (P : Problem) : Setoid {h // P.Feasible h} :=
  ⟨fun x y => P.same.r (P.report x.val) (P.report y.val),
   ⟨fun _ => P.same.refl _, fun h => P.same.symm h, fun h k => P.same.trans h k⟩⟩

def fullAnswer (P : Problem) : Set (Quotient P.same) :=
  {a | ∃ h, P.Feasible h ∧ P.answerClass h = a}

theorem answerClass_eq_iff (P : Problem) (h k : P.Candidate) :
    P.answerClass h = P.answerClass k ↔ P.same.r (P.report h) (P.report k) :=
  Quotient.eq

/-- A classifier stated as a quotient of the surviving candidates has exactly
the same inhabitants, up to equivalence, as the set of realized report classes. -/
noncomputable def candidateQuotientEquiv (P : Problem) :
    Quotient P.candidateSetoid ≃ P.fullAnswer := by
  let f : Quotient P.candidateSetoid → P.fullAnswer := Quotient.lift
    (fun h : {h // P.Feasible h} => ⟨P.answerClass h.val, h.val, h.property, rfl⟩)
    (fun _ _ h => Subtype.ext (Quotient.sound h))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound ((P.answerClass_eq_iff _ _).mp (congrArg Subtype.val h))
  · rintro ⟨_, h, hh, rfl⟩
    exact ⟨Quotient.mk P.candidateSetoid ⟨h, hh⟩, rfl⟩

def Sound (P : Problem) (R : Set (Quotient P.same)) := R ⊆ P.fullAnswer
def Exhaustive (P : Problem) (R : Set (Quotient P.same)) := P.fullAnswer ⊆ R

theorem complete_iff (P : Problem) (R : Set (Quotient P.same)) :
    P.Sound R ∧ P.Exhaustive R ↔ R = P.fullAnswer :=
  ⟨fun h => Set.Subset.antisymm h.1 h.2, fun h => h ▸ ⟨fun _ hx => hx, fun _ hx => hx⟩⟩

theorem unique_full_report (P : Problem) : ∃! R, P.Sound R ∧ P.Exhaustive R :=
  ⟨P.fullAnswer, (P.complete_iff _).mpr rfl, fun R => (P.complete_iff R).mp⟩

theorem exists_answer_iff (P : Problem) : P.fullAnswer.Nonempty ↔ ∃ h, P.Feasible h := by
  constructor
  · rintro ⟨_, h, hh, _⟩
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨P.answerClass h, h, hh, rfl⟩

theorem empty_iff (P : Problem) : P.fullAnswer = ∅ ↔ ∀ h, ¬ P.Feasible h := by
  rw [← Set.not_nonempty_iff_eq_empty, P.exists_answer_iff, not_exists]

/-- Unique class requires both existence and pairwise equivalence on survivors. -/
theorem unique_answer_iff (P : Problem) :
    (∃! a, a ∈ P.fullAnswer) ↔
    (∃ h, P.Feasible h) ∧ ∀ h k, P.Feasible h → P.Feasible k → P.same.r (P.report h) (P.report k) := by
  constructor
  · rintro ⟨a, ha, only⟩
    refine ⟨P.exists_answer_iff.mp ⟨a, ha⟩, fun h k hh hk => (P.answerClass_eq_iff h k).mp ?_⟩
    exact (only _ ⟨h, hh, rfl⟩).trans (only _ ⟨k, hk, rfl⟩).symm
  · rintro ⟨⟨h, hh⟩, same⟩
    refine ⟨P.answerClass h, ⟨h, hh, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (P.answerClass_eq_iff _ _).mpr (same _ _ hk hh)

def ofPredicate {H : Type u} (ok : H → Prop) : Problem where
  Language := H
  Candidate := H
  Output := H
  constraints := ok
  consequence := fun G h => G h
  question := id
  report := id
  same := ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

@[simp] theorem mem_fullAnswer_ofPredicate {H : Type u} (ok : H → Prop) (h : H) :
    Quotient.mk (ofPredicate ok).same h ∈ (ofPredicate ok).fullAnswer ↔ ok h := by
  constructor
  · rintro ⟨x, hx, he⟩
    have e : x = h := Quotient.exact he
    exact e ▸ hx
  · exact fun hh => ⟨h, hh, rfl⟩

/-- An equivalent redescription preserves candidate licensing, with equivalent
reports allowed even when their raw labels change. -/
structure Redescription (P Q : Problem) where
  candidates : P.Candidate ≃ Q.Candidate
  outputs : P.Output ≃ Q.Output
  feasible : ∀ h, P.Feasible h ↔ Q.Feasible (candidates h)
  respects : ∀ a b, P.same.r a b ↔ Q.same.r (outputs a) (outputs b)
  reports : ∀ h, Q.same.r (outputs (P.report h)) (Q.report (candidates h))

namespace Redescription

variable {P Q : Problem} (e : Redescription P Q)

def classes : Quotient P.same ≃ Quotient Q.same := Quotient.congr e.outputs e.respects

theorem classes_report (h : P.Candidate) : e.classes (P.answerClass h) = Q.answerClass (e.candidates h) :=
  Quotient.sound (e.reports h)

/-- Naturality of the complete answer is proved from the structure carried by
the redescription. This is additional to constancy inside one presentation fibre. -/
theorem transport_fullAnswer : e.classes '' P.fullAnswer = Q.fullAnswer := by
  ext a
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨_, (e.feasible h).mp hh, (e.classes_report h).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h, rfl⟩ := e.candidates.surjective k
    exact ⟨_, ⟨h, (e.feasible h).mpr hk, rfl⟩, e.classes_report h⟩

end Redescription
end Problem

/-- Answers may have different types at different grounds. HEq compares two
sections after their ground indices have been identified. -/
theorem invariant_iff_unique_descent {X G : Type*} {A : G → Type*}
    (q : X → G) (onto : Function.Surjective q) (f : (x : X) → A (q x)) :
    (∀ x y, q x = q y → HEq (f x) (f y)) ↔
    ∃! g : (p : G) → A p, ∀ x, g (q x) = f x := by
  constructor
  · intro h
    let g (p : G) : A p := (onto p).choose_spec ▸ f (onto p).choose
    have spec (x : X) : g (q x) = f x := by
      apply eq_of_heq
      exact HEq.trans (eqRec_heq _ _) (h _ x (onto (q x)).choose_spec)
    refine ⟨g, spec, ?_⟩
    intro k hk
    funext p
    obtain ⟨x, rfl⟩ := onto p
    exact (hk x).trans (spec x).symm
  · rintro ⟨g, hg, _⟩ x y h
    rw [← hg x, ← hg y]
    exact (show ∀ (a b : G), a = b → HEq (g a) (g b) from
      fun a b eq => by cases eq; rfl) _ _ h

/-- Two compatible models disagreeing on a reading exclude both a point
prediction from common grounds and the universal entailment of either reading. -/
theorem two_model_no_go {M G V : Type*} {ground : M → G} {value : M → V}
    {m n : M} (same : ground m = ground n) (different : value m ≠ value n) :
    (¬ ∃ g : G → V, ∀ x, g (ground x) = value x) ∧
    (¬ ∀ x, ground x = ground m → value x = value m) ∧
    (¬ ∀ x, ground x = ground m → value x = value n) := by
  refine ⟨?_, fun h => different (h n same.symm).symm, fun h => different (h m rfl)⟩
  rintro ⟨g, hg⟩
  exact different ((hg m).symm.trans ((congrArg g same).trans (hg n)))

/-- A fibre-invariant point rule need not commute with an extra symmetry. -/
theorem swap_no_fixed_choice :
    (∀ x y : Unit, x = y → (fun _ : Unit => false) x = (fun _ : Unit => false) y) ∧
    ¬ ∃ point : Unit → Bool, ∀ x, (!point x) = point x := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  rintro ⟨point, h⟩
  have h0 := h ()
  cases he : point () <;> simp [he] at h0

/-- Finite or infinitary proof rules can expose their own premise indices. -/
structure RuleBook (L : Type u) where
  Rule : Type v
  Arity : Rule → Type w
  premise : (r : Rule) → Arity r → L
  conclusion : Rule → L

namespace RuleBook

variable {L : Type u} (R : RuleBook L)

inductive Derivable (G : Set L) : L → Prop where
  | ground {p} : p ∈ G → Derivable G p
  | step (r : R.Rule) : (∀ i, Derivable G (R.premise r i)) → Derivable G (R.conclusion r)

def Closed (S : Set L) : Prop :=
  ∀ r, (∀ i, R.premise r i ∈ S) → R.conclusion r ∈ S

theorem least_closure (G : Set L) :
    G ⊆ R.Derivable G ∧ R.Closed (R.Derivable G) ∧
      ∀ S : Set L, G ⊆ S → R.Closed S → ∀ p, R.Derivable G p → p ∈ S := by
  refine ⟨fun _ => Derivable.ground, fun r => Derivable.step r, ?_⟩
  intro S contains closed p hp
  induction hp with
  | ground hg => exact contains hg
  | step r _ ih => exact closed r ih

/-- Theorem generation with named rules and grounds (paper Thm. 3.6). -/
def theoryProblem (G : Set L) : Problem where
  Language := L
  Candidate := L
  Output := L
  constraints := G
  consequence := R.Derivable
  question := id
  report := id
  same := (Problem.ofPredicate G).same

theorem theory_fullAnswer (G : Set L) (p : L) :
    (R.theoryProblem G).answerClass p ∈ (R.theoryProblem G).fullAnswer ↔ R.Derivable G p := by
  constructor
  · rintro ⟨x, hx, he⟩
    have e : x = p := Quotient.exact he
    exact e ▸ hx
  · exact fun hp => ⟨p, hp, rfl⟩

end RuleBook
end Foundation.Method
