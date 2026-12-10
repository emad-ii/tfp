import Foundation.Existence
import Foundation.Method
import Foundation.Entropy
import Foundation.KnowledgeWitness

/-! # Intelligent Epistemology: expanded reader statements

These interfaces expose the premises using Lean and Mathlib types.
The imports supply checked proofs, not additional hypotheses in the types
below. This is a selected entry point to the paper, not a replacement for
the full numbered map.
-/

open scoped BigOperators

namespace IntelligentEpistemology

section Inference

/-- §2.1: an admissible singleton instance witnesses consistent inference. -/
theorem consistentInference
    {Sentence Context : Type*}
    (singleton : Sentence → Context)
    (consistent : Context → Prop)
    (valid : Context → Sentence → Prop)
    (reflexive : ∀ p, valid (singleton p) p)
    (existsConsistent : ∃ p, consistent (singleton p)) :
    ∃ g c, consistent g ∧ valid g c := by
  let S : Foundation.Root.Consequence _ _ := ⟨singleton, consistent, valid⟩
  exact S.mu_iff.mp (S.mu_of_reflexive reflexive existsConsistent)

/-- §2.2: consistency of an assertion does not supply its truth.
The soundness bridge and interpreted denial are explicit premises. -/
theorem noSoundDenial
    {Sentence Context : Type*}
    (singleton : Sentence → Context)
    (consistent : Context → Prop)
    (valid : Context → Sentence → Prop)
    (truth : Sentence → Prop)
    (d : Sentence)
    (reflexiveAtDenial : valid (singleton d) d)
    (denotesDenial : truth d ↔ ¬ ∃ g c, consistent g ∧ valid g c)
    (assertionSound : consistent (singleton d) → truth d) :
    ¬ consistent (singleton d) := by
  let S : Foundation.Root.Consequence _ _ := ⟨singleton, consistent, valid⟩
  exact S.no_sound_denial truth d reflexiveAtDenial
    (denotesDenial.trans (not_congr S.mu_iff).symm) assertionSound

end Inference

section Determination

/-- §3.1: invariance on the fibres of an onto readout is exactly the
existence of a unique dependent report on the retained grounds. -/
theorem descent
    {Source Grounds : Type*} {Answer : Grounds → Type*}
    (readout : Source → Grounds)
    (onto : Function.Surjective readout)
    (report : (x : Source) → Answer (readout x)) :
    (∀ x y, readout x = readout y → HEq (report x) (report y)) ↔
      ∃! g : (p : Grounds) → Answer p, ∀ x, g (readout x) = report x :=
  Foundation.Method.invariant_iff_unique_descent readout onto report

/-- §3.2: soundness and exhaustiveness determine the report as a set,
without claiming the report has a unique member. -/
theorem completeReport
    {Candidate Output : Type*}
    (admissible : Set Candidate)
    (report : Candidate → Output)
    (same : Setoid Output) :
    ∃! result : Set (Quotient same),
      result ⊆ (fun x => Quotient.mk same (report x)) '' admissible ∧
        (fun x => Quotient.mk same (report x)) '' admissible ⊆ result := by
  let full := (fun x => Quotient.mk same (report x)) '' admissible
  refine ⟨full, ⟨Set.Subset.rfl, Set.Subset.rfl⟩, ?_⟩
  intro result both
  exact Set.Subset.antisymm both.1 both.2

end Determination

section CountingReference

/-- The closed-form identity behind §11's counting-reference comparison.
The probability law and finite, nonempty atom space are visible in the type. -/
theorem countingReference
    {Atom : Type*} [Fintype Atom] [Nonempty Atom]
    (q : Atom → ℝ)
    (nonnegative : ∀ i, 0 ≤ q i)
    (normalized : ∑ i, q i = 1) :
    (∑ i, q i * Real.log (q i / (Fintype.card Atom : ℝ)⁻¹)) =
      Real.log (Fintype.card Atom) - (-(∑ i, q i * Real.log (q i))) :=
  Foundation.Information.kl_uniform ⟨nonnegative, normalized⟩

/-- The pointwise optimizer equivalence holds over an arbitrary feasible
set of probability laws, including cases with ties. -/
theorem countingOptimizers
    {Atom : Type*} [Fintype Atom] [Nonempty Atom]
    (feasible : Set (Atom → ℝ))
    (laws : ∀ q ∈ feasible, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1)
    {q : Atom → ℝ} (hq : q ∈ feasible) :
    (∀ r ∈ feasible,
      (∑ i, q i * Real.log (q i / (Fintype.card Atom : ℝ)⁻¹)) ≤
        ∑ i, r i * Real.log (r i / (Fintype.card Atom : ℝ)⁻¹)) ↔
      ∀ r ∈ feasible,
        -(∑ i, r i * Real.log (r i)) ≤ -(∑ i, q i * Real.log (q i)) :=
  Foundation.Information.counting_min_iff_max feasible laws hq

end CountingReference

/-- §22.1's coupling example: two marked marginal report probabilities
need not identify the actual-case conditional; this is its exact fibre. -/
theorem actualCaseAttribution (a b r : ℝ) (positiveActual : 0 < a) :
    (∃ x : ℝ,
      (0 ≤ x ∧ 0 ≤ a - x ∧ 0 ≤ b - x ∧ 0 ≤ 1 - a - b + x) ∧
        x / a = r) ↔
      max 0 (a + b - 1) / a ≤ r ∧ r ≤ min a b / a :=
  Foundation.KnowledgeWitness.ActualSuccess.actual_success_fibre a b r positiveActual

end IntelligentEpistemology
