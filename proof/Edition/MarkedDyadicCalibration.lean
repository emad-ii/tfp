import Edition.BranchBitCalibration
import Edition.MarkedHardCharts
set_option genInjectivity false

namespace Edition.MarkedDyadicCalibration
open BranchBitCalibration Optimization RealKLExtension HardEvidenceProjection
open Probability OperationalProduct
open OperationalReadout (Events Raw)
open OperationalJoin (OrderLaws)
open ReadoutAccountingComposition (Mark Partition)
universe u v w
variable {X : Type}

theorem conditioned (L : List X) (sel : X → Bool) (p q : X → Nat) (hp : 0<sumMass L p)
    (same : sameLaw L q (restrict sel p)) (k : Nat) (obs : sumMass L p=eventMass L sel p*2^k) :
    ∃ value, RationalKL.evaluate L q p same.1 hp = some value ∧ ExactBits value k := by
  have he : 0<eventMass L sel p := same.2.1
  obtain ⟨face,fin,_⟩ := (optimizer_iff L sel p q he).mpr same
  let mass : PointScore.Mass := ⟨eventMass L sel p,sumMass L p,he,event_le_total L sel p⟩
  have lo := event_lower L sel q p face hp he fin
  have hi := (hits_minimum_iff L sel q p face hp he fin).mpr same
  refine ⟨_,dite_eq_left fin,all_probes _ k (fun m n=>?_)⟩
  have equiv : LogOrder.lowerCut (RationalKL.finiteValue L q p same.1 hp fin) m n ↔
      LogOrder.lowerCut (eventValue L sel p he) m n := ⟨hi m n,lo m n⟩
  apply equiv.trans
  apply (LogOrder.bracket_cut_iff mass 1 Nat.zero_lt_one m n).trans
  rw [Nat.mul_one]
  exact dyadic_mass _ _ _ _ _ he obs

variable {S : Type u} {E : Type v} {T : Type w} {G : Grid S} {B : Events E} {f : S → S → S}
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=T) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
include O P F D in
/-- A live event read as one part in 2^k in the original observed count row
gives exactly k bits at the reached observations, at every signed probe. The
raw source event selects the cells; the reached chart may have any replication. -/
theorem marked (cell : X → E) (L : List X) (sel : X → Bool) (c : T) (z : Mark R c)
    (cover : Partition B cell L B.top) (sub : Partition B cell (L.filter sel) z.val)
    (k : Nat) (ratio : rows.depth c+1=rows.index c (R.read c z.val)*2^k)
    (q : X→Nat) (reached : MarkedHardRows.ExactRow (G:=G) L (fun i => R.read (R.after c z.val z.property) (cell i)) q) :
    let p := MarkedAccounting.counts R rows cell c
    ∃ (hp : 0<sumMass L p) (value : RationalKL.BitValue), RationalKL.evaluate L q p reached.1 hp=some value ∧ ExactBits value k := by
  have src := MarkedHardRows.source_row C O P R rows F D cell L c cover
  have same := (MarkedHardRows.reached_rival_iff C O P R rows F D cell L sel c z cover sub q).mp reached
  have top := (MarkedHardPartition.top_total (PresentedJoin.countedScale C O P R rows F D) c cell L cover).trans
    (MarkedAccounting.atTop R C rows c)
  have mass := MarkedHardRows.marked_mass C O P R rows F D cell L sel c z sub
  exact ⟨src.1,conditioned L sel _ q src.1 same k (top.trans (ratio.trans (congrArg (· * 2^k) mass.symm)))⟩

end Edition.MarkedDyadicCalibration
#print axioms Edition.MarkedDyadicCalibration.conditioned
#print axioms Edition.MarkedDyadicCalibration.marked
