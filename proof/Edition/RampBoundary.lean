import Edition.NarrowRamp
set_option genInjectivity false

namespace Edition.SectionWeakMarkov.Boundary
open PositiveSection.Dyadic SectionWeakMarkov.Ramp

/-- Conditions on neighborhoods of the *external* model point. The model
parameter is not a conclusion or an axiom of the object theory. -/
structure TailFilter where
  large : (Nat → Prop) → Prop
  proper : ¬ large (fun _ => False)
  upward : ∀ {P Q : Nat → Prop}, large P → (∀ i, P i → Q i) → large Q
  both : ∀ {P Q : Nat → Prop}, large P → large Q → large (fun i => P i ∧ Q i)
  tail : ∀ k, large (fun n => k<n)

structure Ultra extends TailFilter where
  split : ∀ P : Nat → Prop, large P ∨ large (fun i => ¬ P i)

/-- Each bounded digit family is locally constant at the added point.
The uniqueness proof uses only disjointness of distinct finite digits. -/
theorem finiteDigit (F : Ultra) (a : Nat → Nat) (k : Nat) (bound : F.large (fun i => a i≤k)) :
    ∃ v, v≤k ∧ F.large (fun i => a i=v) := by
  induction k with
  | zero =>
    exact ⟨0,Nat.le_refl _,F.upward bound (fun _ h => Nat.eq_zero_of_le_zero h)⟩
  | succ k ih =>
    rcases F.split (fun i => a i ≤ k) with smaller | above
    · obtain ⟨v,vk,hit⟩ := ih smaller
      exact ⟨v,Nat.le_trans vk (Nat.le_succ _),hit⟩
    · exact ⟨k+1,Nat.le_refl _,F.upward (F.both bound above) (fun _ h =>
        Nat.le_antisymm h.1 (Nat.lt_of_not_ge h.2))⟩

theorem uniqueDigit (F : TailFilter) (a : Nat → Nat) {v w}
    (hv : F.large (fun i => a i=v)) (hw : F.large (fun i => a i=w)) : v=w := by
  by_cases eq : v=w
  · exact eq
  · exact False.elim (F.proper (F.upward (F.both hv hw) (fun _ h => eq (h.1.symm.trans h.2))))

/-- A positive comparison at the added point needs one finite level on a
neighborhood of that point, since a natural-valued local witness is locally constant. -/
def StrictAtLimit (F : TailFilter) (x y : Nat → Point) : Prop :=
  ∃ k, F.large (fun n => (x n).hi k < (y n).lo k)

theorem noInputGap (F : TailFilter) : ¬ StrictAtLimit F (fun _ => zero) (fun n => shrink n one) := by
  rintro ⟨k,gap⟩
  apply F.proper (F.upward (F.both gap (F.tail k)) ?_)
  intro n h
  have e := (hiddenDigits h.2 one).1
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h.1 (Nat.le_of_eq e))

theorem outputGap (F : TailFilter) :
    StrictAtLimit F (fun n => stretch n zero) (fun n => stretch n (shrink n one)) :=
  ⟨0,F.upward (F.tail 0) (fun n _ => fixedOutputGap n)⟩

/-- Necessary restriction to isolated fibers of a radius witnessed at the
added point, just for the output ball of radius one centered at zero. -/
def LocalRadiusAtZero (F : TailFilter) : Prop :=
  ∃ r, F.large (fun n => ∀ p, Ball r zero p → Ball 0 (stretch n zero) (stretch n p))

theorem noLocalRadius (F : TailFilter) : ¬ LocalRadiusAtZero F := by
  rintro ⟨r,keeps⟩
  apply F.proper (F.upward (F.both keeps (F.tail (r+2))) ?_)
  intro n h
  obtain ⟨near,apart⟩ := unresolvedAtEveryRadius r n h.2
  exact apart (h.1 _ near)

end Edition.SectionWeakMarkov.Boundary

#print axioms Edition.SectionWeakMarkov.Boundary.TailFilter
#print axioms Edition.SectionWeakMarkov.Boundary.Ultra
#print axioms Edition.SectionWeakMarkov.Boundary.finiteDigit
#print axioms Edition.SectionWeakMarkov.Boundary.uniqueDigit
#print axioms Edition.SectionWeakMarkov.Boundary.StrictAtLimit
#print axioms Edition.SectionWeakMarkov.Boundary.noInputGap
#print axioms Edition.SectionWeakMarkov.Boundary.outputGap
#print axioms Edition.SectionWeakMarkov.Boundary.LocalRadiusAtZero
#print axioms Edition.SectionWeakMarkov.Boundary.noLocalRadius
