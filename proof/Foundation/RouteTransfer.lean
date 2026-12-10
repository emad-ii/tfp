set_option autoImplicit false

namespace IntelligentEpistemology.RouteTransfer

theorem exact_uniform_positive_transfer {W : Type}
    (relevantOld relevantNew acceptOld acceptNew : W → Prop) :
    (∀ w, relevantNew w → acceptNew w → relevantOld w ∧ acceptOld w) ↔
    (∀ B H : W → Prop,
      (∀ w, relevantOld w → acceptOld w → B w) →
      (∀ w, relevantNew w → B w → H w) →
      ∀ w, relevantNew w → acceptNew w → H w) := by
  constructor
  · intro h B H old ent w hr ha
    obtain ⟨hro,hao⟩ := h w hr ha
    exact ent w hr (old w hro hao)
  · intro h w hr ha
    let B : W → Prop := fun v => relevantOld v ∧ acceptOld v
    exact h B B (fun _ a b => ⟨a,b⟩) (fun _ _ b => b) w hr ha

theorem same_positive_route_entailment {W : Type}
    (relevant accept B H : W → Prop)
    (old : ∀ w, relevant w → accept w → B w)
    (ent : ∀ w, relevant w → B w → H w) :
    ∀ w, relevant w → accept w → H w :=
  (exact_uniform_positive_transfer relevant relevant accept accept).mp
    (fun _ hr ha => ⟨hr,ha⟩) B H old ent

theorem widened_route_can_fail :
    let old : Bool → Prop := fun w => w = true
    let new : Bool → Prop := fun _ => True
    let accept : Bool → Prop := fun _ => True
    let B : Bool → Prop := fun w => w = true
    (∀ w, old w → accept w → B w) ∧
    (∀ w, B w → B w) ∧ ¬ (∀ w, new w → accept w → B w) := by
  exact ⟨fun _ h _ => h, fun _ h => h, fun h => Bool.noConfusion (h false True.intro True.intro)⟩

end IntelligentEpistemology.RouteTransfer
