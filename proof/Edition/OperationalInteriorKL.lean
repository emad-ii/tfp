import Edition.SourceApproximation
import Edition.EventApproximation
import Edition.InteriorKL
import Edition.OriginalHistory
set_option genInjectivity false

namespace Edition.OperationalInteriorKL
open Probability
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open RealKLExtension Optimization SourceApproximation
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {X : Type} (xs : List X)

/-- An exhibited sequence of positive-total counts measured against the marked
source. Individual coordinates may vanish. Convergence is tested by the
original order rays, without a probability or entropy distance hypothesis. -/
structure Trace (target : X → S) where
  counts : Nat → X → Nat
  total : ∀ k, 0 < sumMass xs (counts k)
  reads : ∀ i, i ∈ xs → Approaches C (target i)
    (fun k => point G (counts k i) (sumMass xs (counts k)))

private theorem uniform_pairs (xs : List X) (P : X → Nat → Nat → Prop)
    (each : ∀ i, i ∈ xs → ∃ T, ∀ s t, T≤s → T≤t → P i s t) :
    ∃ T, ∀ i, i ∈ xs → ∀ s t, T≤s → T≤t → P i s t := by
  induction xs with
  | nil => exact ⟨0,fun _ h => nomatch h⟩
  | cons i xs ih =>
    obtain ⟨a,head⟩ := each i (.head xs)
    obtain ⟨b,tail⟩ := ih (fun j h => each j (.tail _ h))
    refine ⟨a+b,?_⟩
    intro j h s t hs ht
    cases h with
    | head => exact head s t (Nat.le_trans (Nat.le_add_right _ _) hs) (Nat.le_trans (Nat.le_add_right _ _) ht)
    | tail _ jxs => exact tail j jxs s t (Nat.le_trans (Nat.le_add_left _ _) hs) (Nat.le_trans (Nat.le_add_left _ _) ht)

variable {target : X → S}
include O in
theorem compare_traces (a b : Trace C xs target) (h : Nat) :
    ∃ T, ∀ s t, T≤s → T≤t → CloseLaw xs h (a.counts s) (b.counts t) := by
  have per (i : X) (mem : i ∈ xs) := SourceApproximation.compare C O a.total b.total
    (fun k => count_le (a.counts k) mem) (fun k => count_le (b.counts k) mem)
    (a.reads i mem) (b.reads i mem) (xs.length*h)
  obtain ⟨T,ok⟩ := uniform_pairs xs _ per
  exact ⟨T,fun s t hs ht => EventApproximation.closeLaw_of_coordinates xs h _ _
    (fun i hi => ok i hi s t hs ht)⟩

def law (a : Trace C xs target) : LawName xs where
  counts := a.counts
  positive := a.total
  cauchy := compare_traces C O xs a a

theorem same_readings (a b : Trace C xs target) : Represents xs (law C O xs a) b.counts := by
  intro j
  obtain ⟨T,ok⟩ := compare_traces C O xs a b j
  exact ⟨T,fun k hk => ok k k hk hk⟩

theorem positive_cells [DecidableEq X] (distinct : xs.Nodup) (a : Trace C xs target)
    (live : ∀ i, i ∈ xs → C.lt G.bottom (target i)) (i : X) (mem : i ∈ xs) :
    PositiveLimit xs (fun y => decide (y=i)) a.counts := by
  obtain ⟨d,T,ok⟩ := charged C a.total (fun k => count_le (a.counts k) mem) (a.reads i mem) (live i mem)
  exact ⟨d,T,fun k hk => (InteriorKL.singleton_event xs (a.counts k) i distinct mem).symm ▸ ok k hk⟩

include O in
/-- The KL output is determined for the two actual source rows. Any alternative
normalized traces through the same observations give the same limiting bits. -/
theorem common_limit [DecidableEq X] (distinct : xs.Nodup) {q p : X → S}
    (a : Trace C xs q) (b : Trace C xs p) (qa : ∀ i, i ∈ xs → C.lt G.bottom (q i))
    (pb : ∀ i, i ∈ xs → C.lt G.bottom (p i)) :
    ∃ v : InteriorKL.RealName, ∀ (r : Trace C xs q) (s : Trace C xs p) (h : Nat),
      ∃ T, ∀ k, T ≤ k → ∃ bits : RationalKL.BitValue,
        RationalKL.evaluate xs (r.counts k) (s.counts k) (r.total k) (s.total k) = some bits ∧
        CloseFraction h (v.num k) (v.den k) (InteriorKL.upperNum bits k) (InteriorKL.upperDen bits k) := by
  obtain ⟨v,result,_⟩ := InteriorKL.interior_determination xs distinct (law C O xs a) (law C O xs b)
    (positive_cells C xs distinct a qa) (positive_cells C xs distinct b pb)
  exact ⟨v,fun r s => result r.counts s.counts r.total s.total (same_readings C O xs a r)
    (same_readings C O xs b s)⟩

end Edition.OperationalInteriorKL
#print axioms Edition.OperationalInteriorKL.compare_traces
#print axioms Edition.OperationalInteriorKL.same_readings
#print axioms Edition.OperationalInteriorKL.common_limit
