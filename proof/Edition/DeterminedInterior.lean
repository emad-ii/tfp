import Edition.HistoryKL
import Edition.SourceTopology
set_option genInjectivity false

namespace Edition.OperationalInteriorKL
open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Mark)
open RealKLExtension Optimization SourceApproximation
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {X : Type} [DecidableEq X] (xs : List X) (distinct : xs.Nodup)

/-- The reverse map from an independently proposed approximating histogram.
The same integer row is tested against the original source coordinates. -/
def traceOfRep {x : X → S} (a : Trace C xs x) (Q : Nat → X → Nat) (hQ : ∀ k, 0 < sumMass xs (Q k))
    (same : Represents xs (law C O xs a) Q) : Trace C xs x where
  counts := Q
  total := hQ
  reads i mem := SourceTopology.transfer C O a.total hQ
    (fun k => count_le (a.counts k) mem) (fun k => count_le (Q k) mem) (a.reads i mem) (by
      intro j
      obtain ⟨T,ok⟩ := same j
      exact ⟨T,fun k hk => InteriorKL.coordinate_close xs _ _ j i distinct mem (ok k hk)⟩)

include distinct in
/-- Exact equality of the two test classes. Positive total and a duplicate-free
finite alphabet are the domain of normalized histogram observations. -/
theorem source_iff_represents {x : X → S} (a : Trace C xs x) (Q : Nat → X → Nat)
    (hQ : ∀ k,0<sumMass xs (Q k)) :
    (∀ i, i ∈ xs → Approaches C (x i) (fun k => point G (Q k i) (sumMass xs (Q k)))) ↔
      Represents xs (law C O xs a) Q :=
  ⟨fun h => same_readings C O xs a ⟨Q,hQ,h⟩, fun h => (traceOfRep C O xs distinct a Q hQ h).reads⟩

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (P : PresentedJoin.Presentation C)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable (cell : X → E) (c : K) (z : Mark R c) (prior : ∀ i, History R c (cell i))
variable (refined : ∀ i, History R (R.after c z.val z.property) (cell i))
variable (r : HistoryTrace C R xs cell refined) (s : HistoryTrace C R xs cell prior)

include distinct in
theorem every_path_iff (v : InteriorKL.RealName) :
    HistoryLimit C R xs cell c z prior refined v ↔ InteriorKL.IsLimit xs
      (law C O xs (observedTrace C O R P F D xs cell refined r))
      (law C O xs (observedTrace C O R P F D xs cell prior s)) v := by
  let a := observedTrace C O R P F D xs cell refined r
  let b := observedTrace C O R P F D xs cell prior s
  constructor
  · intro observed Q Q' hQ hQ' eq eq'
    exact observed (historyTrace C O R P F D xs cell refined (traceOfRep C O xs distinct a Q hQ eq))
      (historyTrace C O R P F D xs cell prior (traceOfRep C O xs distinct b Q' hQ' eq'))
  · intro named v w
    exact named _ _ v.total w.total (same_readings C O xs a (observedTrace C O R P F D xs cell refined v))
      (same_readings C O xs b (observedTrace C O R P F D xs cell prior w))

include O P F D distinct r s in
/-- One quantitative determination on the original pre- and post-refinement
records. Every candidate naming the observed limit agrees at every rational
precision. No cost functional is an input. -/
theorem reached_determination (live : ∀ i, i ∈ xs → C.lt G.bottom (R.read c (cell i)))
    (active : ∀ i, i ∈ xs → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i))) :
    ∃ v : InteriorKL.RealName, HistoryLimit C R xs cell c z prior refined v ∧
      ∀ w, HistoryLimit C R xs cell c z prior refined w → InteriorKL.SameReal v w := by
  obtain ⟨v,hit⟩ := reached_limit C O R P F D xs cell distinct c z prior refined r s live active
  have convert := every_path_iff C O xs distinct R P F D cell c z prior refined r s
  exact ⟨v,hit,fun w hw => InteriorKL.limit_unique xs _ _ ((convert v).mp hit) ((convert w).mp hw)⟩

end Edition.OperationalInteriorKL
#print axioms Edition.OperationalInteriorKL.source_iff_represents
#print axioms Edition.OperationalInteriorKL.every_path_iff
#print axioms Edition.OperationalInteriorKL.reached_determination
