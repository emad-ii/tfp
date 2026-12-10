import Foundation.Existence

/-! Release §§3.6, 16.6, 19.1–2 and 20.6, with sets written as predicates.
Type universes and rule arities are unrestricted. -/
namespace Foundation.Method
universe u v w

structure RuleBook (L : Type u) where
  Rule : Type v
  Arity : Rule → Type w
  premise : (r : Rule) → Arity r → L
  conclusion : Rule → L

namespace RuleBook
variable {L : Type u} (R : RuleBook L)

inductive Derivable (G : L → Prop) : L → Prop where
  | ground {p} : G p → Derivable G p
  | step (r : R.Rule) : (∀ i, Derivable G (R.premise r i)) → Derivable G (R.conclusion r)

def Closed (S : L → Prop) : Prop :=
  ∀ r, (∀ i, S (R.premise r i)) → S (R.conclusion r)

theorem least_closure (G : L → Prop) :
    (∀ p, G p → R.Derivable G p) ∧ R.Closed (R.Derivable G) ∧
      ∀ S : L → Prop, (∀ p, G p → S p) → R.Closed S → ∀ p, R.Derivable G p → S p := by
  refine ⟨fun _ => Derivable.ground, fun r => Derivable.step r, ?_⟩
  intro S contains closed p hp
  induction hp with
  | ground hg => exact contains _ hg
  | step r _ ih => exact closed r ih
end RuleBook
end Foundation.Method

namespace Foundation.MethodExtensions
universe u v
open Foundation.Method
structure IdentityCertificate {L : Type u} {Ctx : Type v} (S : Root.Consequence L Ctx) where
  premise : L
  consistent : S.consistent (S.singleton premise)
  reflexiveAt : S.valid (S.singleton premise) premise

theorem IdentityCertificate.mu {L : Type u} {Ctx : Type v} {S : Root.Consequence L Ctx}
    (d : IdentityCertificate S) : S.MU :=
  ⟨(S.singleton d.premise, d.premise), d.consistent, d.reflexiveAt⟩

theorem judgement_witnesses_mu {L : Type u} {Ctx : Type v} (S : Root.Consequence L Ctx)
    {g : Ctx} {c : L} (hg : S.consistent g) (hc : S.valid g c) : S.MU :=
  ⟨(g,c),hg,hc⟩

theorem derivable_outside_premises {L : Type u} (R : RuleBook L)
    {G : L → Prop} {b : L} (hb : ¬ G b) :
    R.Derivable G b ↔ ∃ r, R.conclusion r = b ∧ ∀ i, R.Derivable G (R.premise r i) := by
  constructor
  · intro h
    cases h with
    | ground h => exact (hb h).elim
    | step r premises => exact ⟨r, rfl, premises⟩
  · rintro ⟨r, rfl, premises⟩
    exact .step r premises
end Foundation.MethodExtensions

namespace Foundation.ChannelExtensions
universe u

theorem consequence_transmission {P : Type u} {entails : P → P → Prop}
    (compose : ∀ {x y z}, entails x y → entails y z → entails x z)
    {b p q : P} (bp : entails b p) (pq : entails p q) : entails b q := compose bp pq

theorem mu_survives_refinement {P : Type u} {C E : P → Prop} (V : P → P → Prop)
    (refl : ∀ p, V p p) (survives : ∃ p, C p ∧ E p) :
    MU (fun p => C p ∧ E p) V ∧ MU C V :=
  ⟨mu_of_reflexive _ _ refl survives,
    mu_of_reflexive _ _ refl (survives.imp fun _ h => h.1)⟩
end Foundation.ChannelExtensions

#print axioms Foundation.Method.RuleBook.least_closure
#print axioms Foundation.MethodExtensions.IdentityCertificate.mu
#print axioms Foundation.MethodExtensions.judgement_witnesses_mu
#print axioms Foundation.MethodExtensions.derivable_outside_premises
#print axioms Foundation.ChannelExtensions.consequence_transmission
#print axioms Foundation.ChannelExtensions.mu_survives_refinement
