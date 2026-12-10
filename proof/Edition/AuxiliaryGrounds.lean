import Foundation.MU
import Foundation.RouteTransfer

/-! Core-predicate rendering of the released MURootAudit endpoints. Set-valued
arguments are their membership predicates. All types retain the original universes.
The route-transfer companion is imported from the tagged, byte-identical source. -/
namespace Foundation.MURootAudit

universe u v w b

def Warrants {X : Type u} (C : X → Prop) (claim : X → Prop) : Prop :=
  (∃ x, C x) ∧ ∀ x, C x → claim x

def Possibilities {X : Type u} {A : Type v} (C : X → Prop) (read : X → A) (a : A) : Prop :=
  ∃ x, C x ∧ read x = a

theorem refine_mono {X : Type u} {A : Type v} {C D : X → Prop}
    (h : ∀ x, D x → C x) (read : X → A) :
    ∀ a, Possibilities D read a → Possibilities C read a := by
  intro a ha
  obtain ⟨x, hx, e⟩ := ha
  exact ⟨x, h x hx, e⟩

theorem warrants_of_refine {X : Type u} {C D claim : X → Prop}
    (h : ∀ x, D x → C x) (hd : ∃ x, D x) (hc : Warrants C claim) : Warrants D claim :=
  ⟨hd, fun x hx => hc.2 x (h x hx)⟩

theorem two_survivors_no_point {X : Type u} {A : Type v}
    {C : X → Prop} {read : X → A} {x y : X} (hx : C x) (hy : C y)
    (hne : read x ≠ read y) : ¬ ∃ a, Warrants C (fun z => read z = a) := by
  intro ex
  obtain ⟨_, _, h⟩ := ex
  exact hne ((h x hx).trans (h y hy).symm)

theorem same_MU_witness_no_point :
    MU (fun _ : Unit => True) (fun _ _ : Unit => True) ∧
    (∃ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y ∧ x ≠ y) ∧
    ¬ ∃ b, Warrants (fun _ : Bool => True) (fun x => x = b) := by
  exact ⟨⟨(), (), trivial, trivial⟩, ⟨false, true, rfl, Bool.noConfusion⟩,
    two_survivors_no_point (C := fun _ : Bool => True) (read := id)
      (x := false) (y := true) trivial trivial Bool.noConfusion⟩

theorem invariant_but_unsupported :
    (∀ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y →
      (fun _ : Bool => true) x = (fun _ : Bool => true) y) ∧
    ¬ Warrants (fun _ : Bool => True) (fun x => x = true) :=
  ⟨fun _ _ _ => rfl, fun h => Bool.noConfusion (h.2 false trivial)⟩

theorem coarsest_faithful_repair {X : Type u} {G : Type v} {A : Type w}
    {B : Type b} (q : X → G) (read : X → A) (better : X → B)
    (keepsGround : ∀ x y, better x = better y → q x = q y)
    (keepsAnswer : ∀ x y, better x = better y → read x = read y) :
    ∀ x y, better x = better y → (q x, read x) = (q y, read y) :=
  fun x y h => Prod.ext (keepsGround x y h) (keepsAnswer x y h)

theorem sound_choice_not_a_determination :
    (∀ x : Bool, Possibilities (fun _ : Bool => True) id x) ∧
    ¬ (∀ x y : Bool, (fun _ : Bool => ()) x = (fun _ => ()) y → x = y) :=
  ⟨fun x => ⟨x, trivial, rfl⟩, fun h => Bool.noConfusion (h false true rfl)⟩

def swapTwo : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

theorem exchanged_pair_with_fixed_third :
    swapTwo none = none ∧ swapTwo (some false) = some true ∧
    swapTwo (some true) = some false := ⟨rfl, rfl, rfl⟩

end Foundation.MURootAudit

#print axioms Foundation.MURootAudit.refine_mono
#print axioms Foundation.MURootAudit.warrants_of_refine
#print axioms Foundation.MURootAudit.two_survivors_no_point
#print axioms Foundation.MURootAudit.same_MU_witness_no_point
#print axioms Foundation.MURootAudit.invariant_but_unsupported
#print axioms Foundation.MURootAudit.coarsest_faithful_repair
#print axioms Foundation.MURootAudit.sound_choice_not_a_determination
#print axioms Foundation.MURootAudit.exchanged_pair_with_fixed_third
#print axioms IntelligentEpistemology.RouteTransfer.exact_uniform_positive_transfer
#print axioms IntelligentEpistemology.RouteTransfer.same_positive_route_entailment
#print axioms IntelligentEpistemology.RouteTransfer.widened_route_can_fail
