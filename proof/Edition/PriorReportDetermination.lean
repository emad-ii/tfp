import Edition.Order
import Edition.CredalDetermination
set_option genInjectivity false
namespace Edition.PriorReportDetermination

open Edition.Order.Completion (Phase Holds Scored Minimum)
open Edition.CredalDetermination (DN dnExcluded dnBind dnPure)

universe u v

theorem phaseReport {F S M : Prop} (ms : M → S) (sf : S → F) :
    (∀ p q, Holds F S M p → Holds F S M q → p = q) ∧
      DN (∃ p, Holds F S M p) := by
  refine ⟨Edition.Order.Completion.exclusive ms sf, ?_⟩
  apply dnBind (dnExcluded F)
  intro f
  cases f with
  | inr nf => exact dnPure ⟨.infeasible,nf⟩
  | inl hf =>
    apply dnBind (dnExcluded S)
    intro s
    cases s with
    | inr ns => exact dnPure ⟨.nonfinite,hf,ns⟩
    | inl hs =>
      apply dnBind (dnExcluded M)
      intro im
      exact dnPure (im.elim (fun hm => ⟨.attained,hm⟩)
        (fun nm => ⟨.unattained,hs,nm⟩))

def weakBoundary {X : Type u} {L : Type v} (le : L → L → Prop)
    (D : X → Prop) (cost : X → Option L) (k : L) : Prop :=
  ∀ x v, Scored D cost x v → le k v

/-- The same finite comparisons determine both the minimizer report and the
entire weak lower cut: the cost of a scored candidate lies on that cut
exactly when the candidate minimizes. -/
theorem minimizingIffBoundary {X : Type u} {L : Type v} (le : L → L → Prop)
    (D : X → Prop) (cost : X → Option L) (x : X) (v : L) :
    Minimum le D cost x v ↔ Scored D cost x v ∧ weakBoundary le D cost v := Iff.rfl

theorem boundaryTransport {X : Type u} {L : Type v}
    (le : L → L → Prop) (D : X → Prop) (cost : X → Option L)
    (move : L → L) (reflect : ∀ x y, le (move x) (move y) ↔ le x y) (k : L) :
    weakBoundary le D cost k ↔
    weakBoundary le D (fun x => (cost x).map move) (move k) := by
  constructor
  · intro bound x v scored
    obtain ⟨ok,eq⟩ := scored
    change Option.map move (cost x) = some v at eq
    cases hc : cost x with
    | none =>
      rw [hc] at eq
      cases eq
    | some val =>
      rw [hc] at eq
      have ve : move val = v := Option.some.inj eq
      exact ve ▸ (reflect k val).mpr (bound x val ⟨ok,hc⟩)
  · intro bound x v scored
    obtain ⟨ok,hc⟩ := scored
    apply (reflect k v).mp
    apply bound x (move v)
    exact ⟨ok,congrArg (Option.map move) hc⟩

theorem infimumByCut {L : Type v} (le : L → L → Prop)
    (refl : ∀ x, le x x) (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (B : L → Prop) (i j : L) (first : ∀ k, B k ↔ le k i)
    (second : ∀ k, B k ↔ le k j) : i = j :=
  antisymm ((second i).mp ((first i).mpr (refl i)))
    ((first j).mp ((second j).mpr (refl j)))

end Edition.PriorReportDetermination
#print axioms Edition.PriorReportDetermination.phaseReport
#print axioms Edition.PriorReportDetermination.minimizingIffBoundary
#print axioms Edition.PriorReportDetermination.boundaryTransport
#print axioms Edition.PriorReportDetermination.infimumByCut
