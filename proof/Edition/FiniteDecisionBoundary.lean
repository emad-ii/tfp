set_option genInjectivity false
namespace Edition.FiniteDecisionBoundary

def admissible (P : Prop) : Option Bool → Prop
  | none => True
  | some false => P
  | some true => ¬ P

def score (a : Bool) : Option Bool → Nat
  | none => 0
  | some false => if a then 0 else 1
  | some true => if a then 1 else 0

def Dominates (P : Prop) (b a : Bool) : Prop :=
  (∀ s, admissible P s → score a s ≤ score b s) ∧
    ∃ s, admissible P s ∧ score a s < score b s

def Maximal (P : Prop) (a : Bool) : Prop :=
  ∀ b, ¬ Dominates P b a

theorem nonemptyCredal (P : Prop) : ∃ s, admissible P s :=
  ⟨none, True.intro⟩

theorem irreflexive (P : Prop) (a : Bool) : ¬ Dominates P a a := by
  intro h
  obtain ⟨s,_,lt⟩ := h.2
  exact Nat.lt_irrefl _ lt

theorem falseDominatesTrue (P : Prop) : Dominates P false true ↔ P := by
  constructor
  · intro d
    obtain ⟨s,allow,small⟩ := d.2
    cases s with
    | none => exact False.elim (Nat.lt_irrefl 0 small)
    | some a =>
      cases a with
      | false => exact allow
      | true => exact False.elim (Nat.not_lt_zero 1 small)
  · intro p
    refine ⟨?_, ⟨some false,p,Nat.zero_lt_one⟩⟩
    intro s allow
    cases s with
    | none => exact Nat.le_refl 0
    | some a =>
      cases a with
      | false => exact Nat.zero_le 1
      | true => exact False.elim (allow p)

theorem trueDominatesFalse (P : Prop) : Dominates P true false ↔ ¬ P := by
  constructor
  · intro d
    obtain ⟨s,allow,small⟩ := d.2
    cases s with
    | none => exact False.elim (Nat.lt_irrefl 0 small)
    | some a =>
      cases a with
      | false => exact False.elim (Nat.not_lt_zero 1 small)
      | true => exact allow
  · intro np
    refine ⟨?_, ⟨some true,np,Nat.zero_lt_one⟩⟩
    intro s allow
    cases s with
    | none => exact Nat.le_refl 0
    | some a =>
      cases a with
      | false => exact False.elim (np allow)
      | true => exact Nat.zero_le 1

/-- The nonempty finite two-action claim, for this three-state credal family,
has exactly the strength of the local weak excluded-middle instance. -/
theorem maximalIffWeakDecision (P : Prop) :
    (∃ a, Maximal P a) ↔ (¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h
    cases a with
    | false => exact Or.inr (fun np => ha true ((trueDominatesFalse P).mpr np))
    | true => exact Or.inl (fun p => ha false ((falseDominatesTrue P).mpr p))
  · intro w
    cases w with
    | inl np =>
      refine ⟨true,fun b => ?_⟩
      cases b with
      | false => exact fun d => np ((falseDominatesTrue P).mp d)
      | true => exact irreflexive P true
    | inr nnp =>
      refine ⟨false,fun b => ?_⟩
      cases b with
      | false => exact irreflexive P false
      | true => exact fun d => nnp ((trueDominatesFalse P).mp d)

/-- The paper's positive witness for an outside action is equivalent to
eliminating double negation in this two-action family. -/
theorem outsideIffDoubleNegationElimination (P : Prop) :
    ((¬ Maximal P true) → ∃ b, Dominates P b true) ↔ ((¬ ¬ P) → P) := by
  have maximalTrue : Maximal P true ↔ ¬ P := by
    constructor
    · intro ma hp
      exact ma false ((falseDominatesTrue P).mpr hp)
    · intro np b
      cases b with
      | false => exact fun d => np ((falseDominatesTrue P).mp d)
      | true => exact irreflexive P true
  have witness : (∃ b, Dominates P b true) ↔ P := by
    constructor
    · intro h
      obtain ⟨b,dom⟩ := h
      cases b with
      | false => exact (falseDominatesTrue P).mp dom
      | true => exact False.elim (irreflexive P true dom)
    · exact fun p => ⟨false,(falseDominatesTrue P).mpr p⟩
  constructor
  · intro principle nnp
    exact witness.mp (principle (fun h => nnp (maximalTrue.mp h)))
  · intro eliminate outside
    exact witness.mpr (eliminate (fun np => outside (maximalTrue.mpr np)))

end Edition.FiniteDecisionBoundary

#print axioms Edition.FiniteDecisionBoundary.nonemptyCredal
#print axioms Edition.FiniteDecisionBoundary.falseDominatesTrue
#print axioms Edition.FiniteDecisionBoundary.trueDominatesFalse
#print axioms Edition.FiniteDecisionBoundary.maximalIffWeakDecision

#print axioms Edition.FiniteDecisionBoundary.outsideIffDoubleNegationElimination
