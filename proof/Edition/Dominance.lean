import Init

namespace Edition.Dominance
universe u

def Weak {P : Type u} (v w : P → Nat) := ∀ p, v p ≤ w p
def NegativeStrict {P : Type u} (v w : P → Nat) := Weak v w ∧ ¬ Weak w v

theorem witness_implies_negative {P : Type u} (v w : P → Nat)
    (le : Weak v w) (hit : ∃ p, v p < w p) : NegativeStrict v w :=
  ⟨le,fun rev => hit.elim fun p h => Nat.not_lt_of_ge (rev p) h⟩

/-- Without any choice of a point, strictness of the pointwise order gives
the double negation of a witnessed improvement. -/
theorem negative_implies_double_negated {P : Type u} (v w : P → Nat) (h : NegativeStrict v w) :
    ¬ ¬ ∃ p, v p < w p := fun no =>
  h.2 (fun p => Nat.le_of_not_lt (fun hp => no ⟨p,hp⟩))

theorem finite_witness {P : Type u} (xs : List P) (v w : P → Nat)
    (h : ¬ ∀ p, p ∈ xs → w p ≤ v p) : ∃ p, p ∈ xs ∧ v p < w p := by
  induction xs with
  | nil => exact (h (fun _ hp => nomatch hp)).elim
  | cons x xs ih =>
    cases Nat.lt_or_ge (v x) (w x) with
    | inl yes => exact ⟨x,.head _,yes⟩
    | inr no =>
      have ht : ¬ ∀ p, p ∈ xs → w p ≤ v p := fun ht =>
        h (fun _ m => by cases m with | head => exact no | tail _ hm => exact ht _ hm)
      obtain ⟨p,hp,hs⟩ := ih ht
      exact ⟨p,.tail _ hp,hs⟩

/-- The unrestricted witness principle from §14.4, already for scores 0,1,
decides all propositions. No decidable comparison of propositions is installed. -/
def WitnessPrinciple : Prop := ∀ (P : Type) (v w : P → Nat),
  NegativeStrict v w → ∃ p, v p < w p

theorem witness_iff_excluded_middle : WitnessPrinciple ↔ ∀ p : Prop, p ∨ ¬p := by
  constructor
  · intro witness p
    have dne (s : Prop) (nn : ¬¬s) : s := by
      have h : NegativeStrict (fun _ : PLift s => 0) (fun _ => 1) :=
        ⟨fun _ => Nat.zero_le _,fun rev => nn (fun hs => Nat.not_succ_le_zero _ (rev ⟨hs⟩))⟩
      obtain ⟨pt,_⟩ := witness _ _ _ h
      exact pt.down
    exact dne (p ∨ ¬p) (fun h => h (.inr (fun hp => h (.inl hp))))
  · intro em P v w h
    cases em (∃ p, v p < w p) with
    | inl hit => exact hit
    | inr no => exact (negative_implies_double_negated _ _ h no).elim

end Edition.Dominance
#print axioms Edition.Dominance.witness_implies_negative
#print axioms Edition.Dominance.negative_implies_double_negated
#print axioms Edition.Dominance.finite_witness
#print axioms Edition.Dominance.witness_iff_excluded_middle
