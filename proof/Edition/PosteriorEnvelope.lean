import Edition.ChannelHistory

set_option genInjectivity false

namespace Edition.PosteriorEnvelope

open Edition.Channel Edition.FiniteBayes Edition.ChannelHistory

universe u v
variable {A : Type u} {B : Type v}

private theorem sumLe (xs : List A) (f g : A → Nat) (order : ∀ a, a ∈ xs → f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    show f a + total t f ≤ g a + total t g
    exact Nat.add_le_add (order a (.head _)) (ih (fun x m => order x (.tail _ m)))

private theorem sumMul (xs : List A) (f : A → Nat) (c : Nat) :
    total xs (fun a => f a * c) = total xs f * c := by
  induction xs with
  | nil => exact (Nat.zero_mul c).symm
  | cons a t ih =>
    show f a * c + total t (fun x => f x * c) = (f a + total t f) * c
    rw [ih, Nat.mul_comm (f a) c, Nat.mul_comm (total t f) c, Nat.mul_comm (f a + total t f) c]
    exact (Nat.mul_add _ _ _).symm

/-- Deterministic combine step of the convergence argument for finite rational
laws. The same complete-history likelihood supplies both numerator and
denominator. The certificate itself establishes positive evidence, and the
conclusion bounds the actual posterior's tail without an external scorer. -/
theorem finitePosteriorEnvelope (p : Law A Nat) (h : List (Step A B Nat))
    (near far : A → Bool) (lo hi : Nat)
    (nearPositive : 0 < eventMass p near) (loPositive : 0 < lo)
    (lower : ∀ a, a ∈ p.support → near a = true → p.mass a * lo ≤ raw p.mass h a)
    (upper : ∀ a, a ∈ p.support → far a = true → raw p.mass h a ≤ p.mass a * hi) :
    ∃ q : Law A Nat,
      Replay p h q ∧ HistoryCompatible p h q.atPoint ∧
      eventMass q far * (eventMass p near * lo) ≤ (eventMass p far * hi) * q.scale := by
  have zLower : eventMass p near * lo ≤ retainedMass p h := by
    unfold eventMass retainedMass
    rw [← sumMul]
    exact sumLe _ _ _ (fun a mem => by
      cases eq : near a with
      | false =>
        change 0 * lo ≤ raw p.mass h a
        exact (Nat.zero_mul lo).symm ▸ Nat.zero_le _
      | true => exact lower a mem eq)
  have hz : 0 < retainedMass p h := Nat.lt_of_lt_of_le (Nat.mul_pos nearPositive loPositive) zLower
  obtain ⟨q,r,reads⟩ := replayExists p h hz
  refine ⟨q,r,(historyDetermined p h hz q.atPoint).mpr reads,?_⟩
  have eqs := replayReading r
  have nUpper : eventMass q far ≤ eventMass p far * hi := by
    unfold eventMass
    rw [eqs.1, ← sumMul]
    exact sumLe _ _ _ (fun a mem => by
      cases eq : far a with
      | false =>
        change 0 ≤ 0 * hi
        exact Nat.zero_le _
      | true =>
        change q.mass a ≤ p.mass a * hi
        exact (eqs.2.2 a).symm ▸ upper a mem eq)
  rw [eqs.2.1]
  exact Nat.le_trans (Nat.mul_le_mul_left _ zLower) (Nat.mul_le_mul_right _ nUpper)

#print axioms sumLe
#print axioms sumMul
#print axioms eventMass

#print axioms finitePosteriorEnvelope

end Edition.PosteriorEnvelope
