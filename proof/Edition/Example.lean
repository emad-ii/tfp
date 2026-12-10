import Edition.Cascade
import Edition.RationalKL

namespace Edition.Example
open Edition.Optimization

/-- One recorded event algebra on two labeled atoms, with masses 3 and 1. -/
def reading : Cascade.EventReadout Bool where
  read xs := sumMass xs (fun b => if b then 1 else 3)
  empty := rfl
  disjointStep _ _ _ _ := rfl

def atoms : List Bool := [false,true]

/-- Two competing histograms. The false candidate is the actual readout.
The true candidate gives both atoms equal weight. -/
def histogram (candidate : Bool) (atom : Bool) : Nat :=
  if candidate then 2 else reading.atom atom

def encoded (candidate prior : Bool) : Ratio := cost atoms (histogram candidate) (histogram prior)

/-- The very same two candidates reverse order when the reference changes.
Denote the reference label false for (3,1) and true for the counting law.
Normalizing (2,2) gives the same counting law as (1,1). -/
theorem comparison :
    reading.read atoms = 4 ∧ reading.read [false] = 3 ∧
    (encoded false false).equalValue ⟨1,1⟩ ∧
    (encoded true false).equalValue ⟨16,9⟩ ∧
    (encoded false true).equalValue ⟨27,16⟩ ∧
    (encoded true true).equalValue ⟨1,1⟩ ∧
    best (fun c => encoded c false) [false,true] = some false ∧
    best (fun c => encoded c true) [false,true] = some true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem complete_reports :
    (∀ c, minAt (fun i => encoded i false) (fun i => i ∈ [false,true]) c ↔ c = false) ∧
    (∀ c, minAt (fun i => encoded i true) (fun i => i ∈ [false,true]) c ↔ c = true) := by
  have first := comparison.2.2.2.2.2.2.1
  have second := comparison.2.2.2.2.2.2.2
  constructor
  · intro c
    apply (all_ties _ [false,true] false c first).trans
    cases c with
    | false => exact ⟨fun _ => rfl,fun _ => ⟨.head _, by unfold Ratio.finite; decide,rfl⟩⟩
    | true =>
      exact ⟨fun h => False.elim ((by unfold Ratio.equalValue; decide : ¬ (encoded true false).equalValue (encoded false false)) h.2.2),
        fun h => Bool.noConfusion h⟩
  · intro c
    apply (all_ties _ [false,true] true c second).trans
    cases c with
    | false =>
      exact ⟨fun h => False.elim ((by unfold Ratio.equalValue; decide : ¬ (encoded false true).equalValue (encoded true true)) h.2.2),
        fun h => Bool.noConfusion h⟩
    | true => exact ⟨fun _ => rfl,fun _ => ⟨.tail _ (.head _),by unfold Ratio.finite; decide,rfl⟩⟩
/-- The (3,1) readout against the counting probability has cost code 27/16.
The computed enclosure in bits is (12/64,13/64]. -/
theorem computed_kl_digits :
    let q := histogram false
    let p := histogram true
    let v := RationalKL.finiteValue atoms q p
      (by change 0 < 4; decide) (by change 0 < 4; decide)
      (by unfold Ratio.finite; decide)
    v.divisor = 4 ∧ v.stream.numerator 4 = 13 := by decide

/-- The tagged §13.3 degenerates on the two-atom counting reference.
Both point laws remain in the full report. This checks the concrete
tie counterexample, without an existence theorem for other feasible sets. -/
def pointCost (side : Bool) : Ratio :=
  cost atoms (fun i => if i = side then 1 else 0) (fun _ => 1)

theorem two_point_maxent_tie (c : Bool) :
    minAt pointCost (fun i => i ∈ [false,true]) c := by
  have cert : best pointCost [false,true] = some false := rfl
  apply (all_ties _ [false,true] false c cert).mpr
  cases c with
  | false => exact ⟨.head _,by unfold Ratio.finite; decide,rfl⟩
  | true => exact ⟨.tail _ (.head _),by unfold Ratio.finite; decide,rfl⟩

end Edition.Example
#print axioms Edition.Example.comparison
#print axioms Edition.Example.complete_reports

#print axioms Edition.Example.computed_kl_digits

#print axioms Edition.Example.two_point_maxent_tie
