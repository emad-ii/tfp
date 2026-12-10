import Foundation.Method
import Mathlib.Data.Set.Image
import Mathlib.Order.Fin.Basic

namespace Foundation.Method

namespace Problem

/-- Complete reports in two presentations agree after transporting their
classes. Fidelity (both directions) and a structure-preserving map are the
semantic warrant used in this statement. -/
theorem complete_reports_transport {P Q : Problem} (e : Redescription P Q)
    {S : Set (Quotient P.same)} {T : Set (Quotient Q.same)}
    (hs : P.Sound S ∧ P.Exhaustive S) (ht : Q.Sound T ∧ Q.Exhaustive T) :
    e.classes '' S = T := by
  rw [(P.complete_iff _).mp hs, (Q.complete_iff _).mp ht]
  exact e.transport_fullAnswer

/-- Successive changes of presentation act by successive images. -/
theorem transport_twice {P Q R : Problem} (e : Redescription P Q) (f : Redescription Q R) :
    (f.classes ∘ e.classes) '' P.fullAnswer = R.fullAnswer := by
  rw [Set.image_comp, e.transport_fullAnswer, f.transport_fullAnswer]

/-- A failure certificate may itself be a complete report. -/
theorem complete_empty_iff (P : Problem) :
    (P.Sound ∅ ∧ P.Exhaustive ∅) ↔ ∀ h, ¬ P.Feasible h := by
  rw [P.complete_iff, eq_comm, P.empty_iff]

end Problem

namespace Countermodels

def pair : Problem := Problem.ofPredicate (fun _ : Bool => True)

def mergedPair : Problem := { pair with same := ⟨fun _ _ => True,
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩ }

theorem symmetric_pair_plural :
    (∃! R, pair.Sound R ∧ pair.Exhaustive R) ∧
    ¬ (∃! a, a ∈ pair.fullAnswer) := by
  refine ⟨pair.unique_full_report, fun h => ?_⟩
  have absurdEq : false = true := (pair.unique_answer_iff.mp h).2 false true trivial trivial
  cases absurdEq

theorem merged_pair_unique_class : ∃! a, a ∈ mergedPair.fullAnswer :=
  mergedPair.unique_answer_iff.mpr ⟨⟨false, trivial⟩, fun _ _ _ _ => trivial⟩

/-- Complementing the raw representative leaves the merged answer-class fixed.
There is no representative fixed by this automorphism. -/
theorem unique_class_without_fixed_representative :
    (∃! a, a ∈ mergedPair.fullAnswer) ∧
    (∀ b : Bool, mergedPair.answerClass (!b) = mergedPair.answerClass b) ∧
    ¬ ∃ b : Bool, (!b) = b := by
  refine ⟨merged_pair_unique_class, fun b => (mergedPair.answerClass_eq_iff _ _).mpr trivial, ?_⟩
  rintro ⟨b, hb⟩
  cases b <;> contradiction

/-- If the grounds name a candidate, the corresponding singleton is complete. -/
theorem selector_refines_problem (b : Bool) :
    ∃! a, a ∈ (Problem.ofPredicate (· = b)).fullAnswer := by
  apply (Problem.unique_answer_iff _).mpr
  exact ⟨⟨b, rfl⟩, fun _ _ (h : _ = b) (k : _ = b) => h.trans k.symm⟩

/-- On a ground never presented, the value of a descended rule is free. -/
theorem uncovered_ground :
    ∃ f g : Bool → Bool, f ≠ g ∧ ∀ x : Unit, f ((fun _ : Unit => false) x) = g false := by
  refine ⟨id, fun _ => false, ?_, fun _ => rfl⟩
  intro h
  have absurdEq : true = false := congrFun h true
  cases absurdEq

/-- The two concrete MU models have the same identity-sequent data. Their
answers to the extra query differ, ruling out descent even for this one bit. -/
theorem mu_does_not_determine_consequence :
    (∀ s : Bool, (Foundation.Root.tokenPractice s).MU) ∧
    ¬ ∃ k : Unit → Prop, ∀ s : Bool, k () = (Foundation.Root.tokenPractice s).valid false true := by
  refine ⟨Foundation.Root.token_mu, ?_⟩
  rintro ⟨k, hk⟩
  have h := (hk false).symm.trans (hk true)
  exact Foundation.Root.two_logics.2.2.1 (h.mpr Foundation.Root.two_logics.2.2.2)

/-- A semantic two-model test with a *specified* family of observations. -/
theorem two_model_test {M Test Obs V : Type*} (readout : M → Test → Obs) (query : M → V)
    {a b : M} (agree : ∀ t, readout a t = readout b t) (disagree : query a ≠ query b) :
    ¬ ∃ predict : (Test → Obs) → V, ∀ m, predict (readout m) = query m :=
  (two_model_no_go (ground := readout) (funext agree) disagree).1

/-- A scalar order on three truth levels admits reflexive consistent inference.
The middle truth level has no Boolean complement for the inherited meet/join. -/
def threeLevels : Foundation.Root.Consequence (Fin 3) (Fin 3) where
  singleton := id
  consistent := fun p => p ≠ 0
  valid := (· ≤ ·)

theorem mu_with_nonBoolean_chain :
    threeLevels.MU ∧ ¬ ∃ c : Fin 3, min 1 c = 0 ∧ max 1 c = 2 := by
  refine ⟨threeLevels.mu_of_reflexive (fun p => (show p ≤ p from le_rfl)) ⟨1, by change (1 : Fin 3) ≠ 0; decide⟩, ?_⟩
  decide

end Countermodels
end Foundation.Method
