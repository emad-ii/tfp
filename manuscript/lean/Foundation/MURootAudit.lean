import Foundation.MU
import Foundation.Determination
import Mathlib.Data.Set.Basic

/-! A sole-foundation audit, not an attempt to import domain facts into MU.
The declarations use Lean's ambient logic. `MU` is an object-level existential. -/
namespace Foundation.MURootAudit

universe u v w

/-- A claim about a stipulated class of completions is warranted by it if the
class is nonempty and the claim holds in every completion. This nonvacuous
notion is distinct from the usual syntactic closure of an inconsistent theory. -/
def Warrants {X : Type u} (C : Set X) (claim : X → Prop) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, claim x

/-- Possible answer values retain distinctions between worlds only when the
stipulated query retains them. -/
def Possibilities {X : Type u} {A : Type v} (C : Set X) (read : X → A) : Set A :=
  read '' C

/-- Soundness means no fabricated possible answer; completeness means no
silent deletion of one. Neither requirement is a model-selection axiom. -/
theorem full_answer_iff {X : Type u} {A : Type v} (C : Set X) (read : X → A)
    (R : Set A) :
    (R ⊆ Possibilities C read ∧ Possibilities C read ⊆ R) ↔
      R = Possibilities C read := by
  exact ⟨fun h => Set.Subset.antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- A warranted point is exactly a nonempty answer family collapsed to a
singleton, not a point obtained by selecting from a larger family. -/
theorem point_iff {X : Type u} {A : Type v} (C : Set X) (read : X → A) (a : A) :
    Warrants C (fun x => read x = a) ↔ Possibilities C read = {a} := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact h y hy
    · intro b hb
      have hba : b = a := hb
      exact ⟨x, hx, (h x hx).trans hba.symm⟩
  · intro h
    have ha : a ∈ Possibilities C read := h ▸ (show a ∈ ({a} : Set A) from rfl)
    rcases ha with ⟨x, hx, _⟩
    refine ⟨⟨x, hx⟩, fun y hy => ?_⟩
    have hy' : read y ∈ Possibilities C read := ⟨y, hy, rfl⟩
    rw [h] at hy'
    exact hy'

/-- An observation acts by intersection with the previous admissible class.
It changes the possible answers by an image; it does not choose a prior or
weight the surviving answers. -/
theorem refine_readout {X : Type u} {A : Type v} {O : Type w}
    (C : Set X) (read : X → A) (obs : X → O) (o : O) :
    Possibilities (C ∩ obs ⁻¹' {o}) read =
      {a | ∃ x ∈ C, obs x = o ∧ read x = a} := by
  ext a
  constructor
  · rintro ⟨x, ⟨hx, ho⟩, h⟩
    exact ⟨x, hx, ho, h⟩
  · rintro ⟨x, hx, ho, h⟩
    exact ⟨x, ⟨hx, ho⟩, h⟩

/-- Coarsening a query is a lossless comparison only on the image being
reported; exact composition needs no probabilistic model. -/
theorem through_readout {X : Type u} {A : Type v} {B : Type w}
    (C : Set X) (read : X → A) (project : A → B) :
    Possibilities C (project ∘ read) = project '' Possibilities C read := by
  ext b
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨read x, ⟨x, hx, rfl⟩, h⟩
  · rintro ⟨a, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, h⟩

/-- Narrower compatible grounds can delete possibilities but cannot create them. -/
theorem refine_mono {X : Type u} {A : Type v} {C D : Set X}
    (h : D ⊆ C) (read : X → A) :
    Possibilities D read ⊆ Possibilities C read := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- If a forced result survives a consistent refinement, it stays forced. -/
theorem warrants_of_refine {X : Type u} {C D : Set X} {claim : X → Prop}
    (h : D ⊆ C) (hd : D.Nonempty) (hc : Warrants C claim) : Warrants D claim :=
  ⟨hd, fun x hx => hc.2 x (h hx)⟩

/-- Same allowed completions, different surviving values: both proposed
point conclusions fail, without any appeal to a prior or choice. -/
theorem two_survivors_no_point {X : Type u} {A : Type v}
    {C : Set X} {read : X → A} {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (hne : read x ≠ read y) : ¬ ∃ a, Warrants C (fun z => read z = a) := by
  rintro ⟨a, ⟨_, h⟩⟩
  exact hne ((h x hx).trans (h y hy).symm)

/-- The smallest separation: the same fixed MU witness is compatible
with two different answers to an entirely unmeasured Boolean query.
MU does not identify that query or privilege either answer. -/
theorem same_MU_witness_no_point :
    MU (fun _ : Unit => True) (fun _ _ : Unit => True) ∧
    (∃ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y ∧ x ≠ y) ∧
    ¬ ∃ b, Warrants (Set.univ : Set Bool) (fun x => x = b) := by
  refine ⟨⟨(), (), trivial, trivial⟩, ⟨false, true, rfl, Bool.noConfusion⟩, ?_⟩
  exact two_survivors_no_point (Set.mem_univ false) (Set.mem_univ true)
    (read := id) Bool.noConfusion

/-- A presentation-independent answer need not be right: soundness is not
implied by factorization. No additional premise is required to observe the fork. -/
theorem invariant_but_unsupported :
    (∀ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y →
      (fun _ : Bool => true) x = (fun _ : Bool => true) y) ∧
    ¬ Warrants (Set.univ : Set Bool) (fun x => x = true) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  exact fun h => Bool.noConfusion (h.2 false (Set.mem_univ false))

/-- Keeping the old ground and the queried value adds only the
distinctions that this particular readout needs. A faithful finer
presentation cannot identify a pair the canonical repair distinguishes. -/
theorem coarsest_faithful_repair {X : Type u} {G : Type v} {A : Type w}
    {B : Type*} (q : X → G) (read : X → A) (better : X → B)
    (keepsGround : ∀ x y, better x = better y → q x = q y)
    (keepsAnswer : ∀ x y, better x = better y → read x = read y) :
    ∀ x y, better x = better y → (q x, read x) = (q y, read y) := by
  intro x y h
  exact Prod.ext (keepsGround x y h) (keepsAnswer x y h)

/-- An always-permitted choice need not be the point fixed by the grounds. -/
theorem sound_choice_not_a_determination :
    (∀ x : Bool, x ∈ Possibilities (Set.univ : Set Bool) id) ∧
    ¬ (∀ x y : Bool, (fun _ : Bool => ()) x = (fun _ => ()) y → x = y) := by
  refine ⟨fun x => ⟨x, Set.mem_univ x, rfl⟩, ?_⟩
  exact fun h => Bool.noConfusion (h false true rfl)

def swapTwo : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

/-- Exchanging a pair does not eliminate a third compatible fixed point. -/
theorem exchanged_pair_with_fixed_third :
    swapTwo none = none ∧ swapTwo (some false) = some true ∧
    swapTwo (some true) = some false := by decide

#print axioms coarsest_faithful_repair
#print axioms sound_choice_not_a_determination
#print axioms exchanged_pair_with_fixed_third
#print axioms full_answer_iff
#print axioms point_iff
#print axioms refine_readout
#print axioms through_readout
#print axioms refine_mono
#print axioms warrants_of_refine
#print axioms two_survivors_no_point
#print axioms same_MU_witness_no_point
#print axioms invariant_but_unsupported

end Foundation.MURootAudit
