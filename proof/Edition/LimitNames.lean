import Edition.RampBoundary
set_option genInjectivity false

namespace Edition.SectionWeakMarkov.Glue
open PositiveSection.Dyadic SectionWeakMarkov.Ramp SectionWeakMarkov.Boundary

/-- External Boolean decision for membership in the model ultrafilter.
It permits construction of actual digit data in Type, rather than elimination
of a mere existence proof into Type. -/
structure SelectedUltra extends Ultra where
  usable : ∀ P : Nat → Prop, Decidable (large P)

private def selectDigit (F : SelectedUltra) (a : Nat → Nat) :
    (k : Nat) → F.large (fun n => a n≤k) → {v : Nat // v≤k ∧ F.large (fun n => a n=v)}
  | 0,bound => ⟨0,Nat.le_refl _,F.upward bound (fun _ h => Nat.eq_zero_of_le_zero h)⟩
  | k+1,bound =>
    match F.usable (fun n => a n≤k) with
    | .isTrue below =>
      let v := selectDigit F a k below
      ⟨v.val,Nat.le_trans v.property.1 (Nat.le_succ _),v.property.2⟩
    | .isFalse reject =>
      let above := (F.split (fun n => a n≤k)).resolve_left reject
      ⟨k+1,Nat.le_refl _,F.upward (F.both bound above)
          (fun _ h => Nat.le_antisymm h.1 (Nat.lt_of_not_ge h.2))⟩

private def digit (F : SelectedUltra) (a : Nat → Nat) (k : Nat) (bound : ∀ n, a n≤k) :=
  selectDigit F a k (F.upward (F.tail 0) (fun n _ => bound n))

private theorem transfer (F : TailFilter) {a b : Nat → Nat} {x y : Nat} (P : Nat → Nat → Prop)
    (test : Decidable (P x y)) (hx : F.large (fun n => a n=x)) (hy : F.large (fun n => b n=y))
    (pointwise : ∀ n, P (a n) (b n)) : P x y := by
  cases test with
  | isTrue yes => exact yes
  | isFalse no =>
    exact False.elim (F.proper (F.upward (F.both hx hy)
      (fun n h => no (h.1 ▸ h.2 ▸ pointwise n))))

private def low (F : SelectedUltra) (u : Nat → Point) (k : Nat) :=
  digit F (fun n => (u n).lo k) (grid k) (fun n => Nat.le_trans ((u n).ordered k) ((u n).bounded k))

private def high (F : SelectedUltra) (u : Nat → Point) (k : Nat) :=
  digit F (fun n => (u n).hi k) (grid k) (fun n => (u n).bounded k)

/-- Actual assembly of the limiting *name* from all isolated names.
Each constraint involves only finitely many digits. -/
def limitName (F : SelectedUltra) (u : Nat → Point) : Point where
  lo := fun k => (low F u k).val
  hi := fun k => (high F u k).val
  ordered := fun k => transfer F.toTailFilter (fun a b => a≤b) inferInstance
    (low F u k).property.2 (high F u k).property.2 (fun n => (u n).ordered k)
  bounded := fun k => (high F u k).property.1
  narrow := fun k => transfer F.toTailFilter (fun a b => a≤b+2) inferInstance
    (high F u k).property.2 (low F u k).property.2 (fun n => (u n).narrow k)
  lowerStep := fun k => transfer F.toTailFilter (fun a b => a+a≤b) inferInstance
    (low F u k).property.2 (low F u (k+1)).property.2 (fun n => (u n).lowerStep k)
  upperStep := fun k => transfer F.toTailFilter (fun a b => a≤b+b) inferInstance
    (high F u (k+1)).property.2 (high F u k).property.2 (fun n => (u n).upperStep k)

theorem limitLow (F : SelectedUltra) (u : Nat → Point) (k : Nat) :
    F.large (fun n => (u n).lo k = (limitName F u).lo k) := (low F u k).property.2

theorem limitHigh (F : SelectedUltra) (u : Nat → Point) (k : Nat) :
    F.large (fun n => (u n).hi k = (limitName F u).hi k) := (high F u k).property.2

/-- Two families agreeing on a neighborhood produce identical digits.
This is the compatibility used to restrict or extend a local section. -/
theorem restrictDigits (F : SelectedUltra) (u v : Nat → Point) {A : Nat → Prop}
    (large : F.large A) (k : Nat)
    (agree : ∀ n, A n → (u n).lo k=(v n).lo k ∧ (u n).hi k=(v n).hi k) :
    (limitName F u).lo k=(limitName F v).lo k ∧ (limitName F u).hi k=(limitName F v).hi k := by
  constructor
  · apply uniqueDigit F.toTailFilter (fun n => (u n).lo k) (limitLow F u k)
    exact F.upward (F.both large (limitLow F v k))
      (fun n h => ((agree n h.1).1).trans h.2)
  · apply uniqueDigit F.toTailFilter (fun n => (u n).hi k) (limitHigh F u k)
    exact F.upward (F.both large (limitHigh F v k))
      (fun n h => ((agree n h.1).2).trans h.2)

theorem rightInverseAtLimit (F : SelectedUltra) (u : Nat → Point) (k : Nat) :
    (limitName F (fun n => stretch n (shrink n (u n)))).lo k=(limitName F u).lo k ∧
    (limitName F (fun n => stretch n (shrink n (u n)))).hi k=(limitName F u).hi k :=
  restrictDigits F _ _ (F.tail 0) k (fun n _ => rightInverseDigits n k (u n))

theorem strictAtLimit_iff (F : SelectedUltra) (u v : Nat → Point) :
    Lt (limitName F u) (limitName F v) ↔ StrictAtLimit F.toTailFilter u v := by
  constructor
  · rintro ⟨k,sep⟩
    exact ⟨k,F.upward (F.both (limitHigh F u k) (limitLow F v k)) (fun n h => by
      change (u n).hi k < (v n).lo k
      rw [h.1,h.2]
      exact sep)⟩
  · rintro ⟨k,sep⟩
    refine ⟨k, Nat.lt_of_not_ge (fun rev => F.proper (F.upward
      (F.both sep (F.both (limitHigh F u k) (limitLow F v k))) ?_))⟩
    intro n h
    have bad := h.1
    rw [h.2.1,h.2.2] at bad
    exact Nat.not_lt_of_ge rev bad

theorem limitingComparison (F : SelectedUltra) :
    Lt (limitName F (fun n => stretch n zero)) (limitName F (fun n => stretch n (shrink n one))) ∧
    ¬ Lt (limitName F (fun _ => zero)) (limitName F (fun n => shrink n one)) :=
  ⟨(strictAtLimit_iff F _ _).mpr (outputGap _), fun h => noInputGap _ ((strictAtLimit_iff F _ _).mp h)⟩

end Edition.SectionWeakMarkov.Glue

#print axioms Edition.SectionWeakMarkov.Glue.SelectedUltra
#print axioms Edition.SectionWeakMarkov.Glue.limitName
#print axioms Edition.SectionWeakMarkov.Glue.limitLow
#print axioms Edition.SectionWeakMarkov.Glue.limitHigh
#print axioms Edition.SectionWeakMarkov.Glue.restrictDigits
#print axioms Edition.SectionWeakMarkov.Glue.rightInverseAtLimit
#print axioms Edition.SectionWeakMarkov.Glue.strictAtLimit_iff
#print axioms Edition.SectionWeakMarkov.Glue.limitingComparison
