namespace Foundation

universe u

/-- A valid passage from a consistent premise, in the paper's one-premise witness form. -/
def MU {P : Type u} (Consistent : P → Prop) (Valid : P → P → Prop) : Prop :=
  ∃ p c, Consistent p ∧ Valid p c

/-- Intelligent Epistemology, Theorem 2.1: reflexivity provides the witness. -/
theorem mu_of_reflexive {P : Type u} (Consistent : P → Prop) (Valid : P → P → Prop)
    (reflexive : ∀ p, Valid p p) (hasConsistentPremise : ∃ p, Consistent p) :
    MU Consistent Valid := by
  obtain ⟨p, hp⟩ := hasConsistentPremise
  exact ⟨p, p, hp, reflexive p⟩

/-- A proposed denial cannot be both consistent and a correct denial of the instance it witnesses. -/
theorem no_consistent_denial {P : Type u} (Consistent : P → Prop) (Valid : P → P → Prop)
    (reflexive : ∀ p, Valid p p) (denial : P)
    (expressesDenial : Consistent denial → ¬ MU Consistent Valid) :
    ¬ Consistent denial := by
  intro h
  exact expressesDenial h ⟨denial, denial, h, reflexive denial⟩

#print axioms mu_of_reflexive
#print axioms no_consistent_denial

end Foundation
