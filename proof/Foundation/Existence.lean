import Foundation.MU

/-! The public paper's Definitions 1.1–1.3 and Theorem 2.1.
Both premise contexts and object sentences are parameters. No object negation
or transitivity, model, agent, decision procedure or probability scale is used. -/

namespace Foundation.Root

universe u v

structure Consequence (L : Type u) (Ctx : Type v) where
  singleton : L → Ctx
  consistent : Ctx → Prop
  valid : Ctx → L → Prop

namespace Consequence

variable {L : Type u} {Ctx : Type v} (S : Consequence L Ctx)

def CI (instance_ : Ctx × L) : Prop :=
  S.consistent instance_.1 ∧ S.valid instance_.1 instance_.2

def MU : Prop := ∃ instance_, S.CI instance_

theorem mu_iff : S.MU ↔ ∃ g c, S.consistent g ∧ S.valid g c := by
  constructor
  · rintro ⟨⟨g, c⟩, h⟩
    exact ⟨g, c, h⟩
  · rintro ⟨g, c, h⟩
    exact ⟨(g, c), h⟩

/-- The reflexive singleton proof embeds the existing one-premise theorem in
the language of the paper, where CI can also have a general premise context. -/
theorem mu_of_reflexive (refl : ∀ p, S.valid (S.singleton p) p)
    (someConsistent : ∃ p, S.consistent (S.singleton p)) : S.MU := by
  obtain ⟨p, c, hp, hc⟩ := Foundation.mu_of_reflexive
    (fun p => S.consistent (S.singleton p)) (fun p => S.valid (S.singleton p)) refl someConsistent
  exact ⟨(S.singleton p, c), hp, hc⟩

/-- A sound interpretation of a particular object sentence as a denial is an
explicit premise. The object and meta levels need no common negation symbol. -/
theorem no_consistent_denial (d : L) (refl : S.valid (S.singleton d) d)
    (soundDenial : S.consistent (S.singleton d) → ¬ S.MU) : ¬ S.consistent (S.singleton d) :=
  fun hd => soundDenial hd ⟨(S.singleton d, d), hd, refl⟩

/-- The object sentence's interpreted content and the soundness of asserting
it are separate premises. No truth follows from mere consistency. -/
theorem no_sound_denial (truth : L → Prop) (d : L)
    (refl : S.valid (S.singleton d) d)
    (denotesDenial : truth d ↔ ¬ S.MU)
    (assertionSound : S.consistent (S.singleton d) → truth d) :
    ¬ S.consistent (S.singleton d) :=
  S.no_consistent_denial d refl (fun hc => denotesDenial.mp (assertionSound hc))

/-- The weakest sufficient proposition, in the entailment preorder. -/
theorem weakest_sufficient :
    (S.MU → S.MU) ∧ ∀ H : Prop, (H → ∃ i, S.CI i) → (H → S.MU) :=
  ⟨id, fun _ h => h⟩

end Consequence

/-- Two reflexive and transitive practices on the same two tokens. In a
language of compatible atoms, the extra licensed sequent is b ⊢ true. -/
def tokenPractice (extra : Bool) : Consequence Bool Bool where
  singleton := id
  consistent := fun _ => True
  valid := fun p c => p = c ∨ (extra = true ∧ c = true)

theorem token_reflexive (s p : Bool) : (tokenPractice s).valid p p := Or.inl rfl

theorem token_transitive (s : Bool) {p q r : Bool} :
    (tokenPractice s).valid p q → (tokenPractice s).valid q r → (tokenPractice s).valid p r := by
  intro hp hq
  rcases hq with h | h
  · exact h ▸ hp
  · exact Or.inr h

theorem token_mu (s : Bool) : (tokenPractice s).MU :=
  (tokenPractice s).mu_of_reflexive (token_reflexive s) ⟨false, trivial⟩

theorem two_logics :
    (tokenPractice false).MU ∧ (tokenPractice true).MU ∧
    ¬ (tokenPractice false).valid false true ∧ (tokenPractice true).valid false true := by
  exact ⟨token_mu _, token_mu _, fun h => h.elim Bool.noConfusion
    (fun e => Bool.noConfusion e.1), Or.inr ⟨rfl, rfl⟩⟩

theorem reflexive_without_consistent :
    ∃ S : Consequence Unit Unit, (∀ p, S.valid (S.singleton p) p) ∧ ¬ S.MU := by
  exact ⟨⟨id, fun _ => False, fun _ _ => True⟩, fun _ => trivial, fun ⟨_, h, _⟩ => h⟩

theorem consistent_without_valid :
    ∃ S : Consequence Unit Unit, (∃ p, S.consistent (S.singleton p)) ∧ ¬ S.MU := by
  exact ⟨⟨id, fun _ => True, fun _ _ => False⟩, ⟨(), trivial⟩, fun ⟨_, _, h⟩ => h⟩

/-- A false statement can have a syntactically consistent premise set. Even
reflexivity and the correct interpretation of a denial do not make such a
premise assertion sound. This is the reverse stress test for Corollary 2.2. -/
theorem denial_consistency_countermodel :
    ∃ (S : Consequence Bool Bool) (truth : Bool → Prop) (d : Bool),
      (∀ p, S.valid (S.singleton p) p) ∧
      (∃ p, S.consistent (S.singleton p)) ∧
      (truth d ↔ ¬ S.MU) ∧ S.consistent (S.singleton d) ∧ ¬ truth d := by
  refine ⟨tokenPractice false, (fun _ => False), false, token_reflexive false,
    ⟨false, trivial⟩, ?_, trivial, id⟩
  exact ⟨False.elim, fun h => h (token_mu false)⟩

end Foundation.Root
