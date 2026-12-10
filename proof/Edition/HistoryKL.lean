import Edition.OperationalInteriorKL
import Edition.WeakHistory
import Edition.ReadoutAccountingComposition
set_option genInjectivity false

namespace Edition.OperationalInteriorKL
open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition Mark)
open SourceApproximation RealKLExtension Optimization
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (P : PresentedJoin.Presentation C)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable {X : Type} (xs : List X) (cell : X → E) {c : K}
variable (hist : (i : X) → History R c (cell i))

/-- A finite experiment compares rational frequencies with each value obtained
by evaluating its history from the marked primitive observations. -/
structure HistoryTrace where
  counts : Nat → X → Nat
  total : ∀ k, 0 < sumMass xs (counts k)
  measured : ∀ i, i ∈ xs → ∀ s, Evaluates C R (hist i) s →
    Approaches C s (fun k => point G (counts k i) (sumMass xs (counts k)))

def observedTrace (t : HistoryTrace C R xs cell hist) :
    Trace C xs (fun i => R.read c (cell i)) where
  counts := t.counts
  total := t.total
  reads i hi := t.measured i hi _ ((WeakObservations.original_history C O R P F D _ _).mpr rfl)

def historyTrace (t : Trace C xs (fun i => R.read c (cell i))) : HistoryTrace C R xs cell hist where
  counts := t.counts
  total := t.total
  measured i hi _ h := ((WeakObservations.original_history C O R P F D _ _).mp h).symm ▸ t.reads i hi

/-- A positive live refinement supplies both named source contexts. The
strict-interior test is on the actual prior and conditional cell readings.
The candidate is tested against every pair of independent admissible traces. -/
def HistoryLimit (c : K) (z : Mark R c) (prior : ∀ i, History R c (cell i))
    (refined : ∀ i, History R (R.after c z.val z.property) (cell i)) (v : InteriorKL.RealName) : Prop :=
  ∀ (r : HistoryTrace C R xs cell refined) (s : HistoryTrace C R xs cell prior) (h : Nat),
    ∃ T, ∀ k, T ≤ k → ∃ bits : RationalKL.BitValue,
      RationalKL.evaluate xs (r.counts k) (s.counts k) (r.total k) (s.total k) = some bits ∧
      CloseFraction h (v.num k) (v.den k) (InteriorKL.upperNum bits k) (InteriorKL.upperDen bits k)

include O P F D in
theorem reached_limit [DecidableEq X] (distinct : xs.Nodup) (c : K) (z : Mark R c)
    (prior : ∀ i, History R c (cell i)) (refined : ∀ i, History R (R.after c z.val z.property) (cell i))
    (r : HistoryTrace C R xs cell refined) (s : HistoryTrace C R xs cell prior)
    (live : ∀ i, i ∈ xs → C.lt G.bottom (R.read c (cell i)))
    (active : ∀ i, i ∈ xs → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i))) :
    ∃ v : InteriorKL.RealName, HistoryLimit C R xs cell c z prior refined v := by
  obtain ⟨v,lim⟩ := common_limit C O xs distinct
    (observedTrace C O R P F D xs cell refined r) (observedTrace C O R P F D xs cell prior s) active live
  exact ⟨v,fun q p => lim (observedTrace C O R P F D xs cell refined q) (observedTrace C O R P F D xs cell prior p)⟩

end Edition.OperationalInteriorKL
#print axioms Edition.OperationalInteriorKL.observedTrace
#print axioms Edition.OperationalInteriorKL.historyTrace
#print axioms Edition.OperationalInteriorKL.reached_limit
