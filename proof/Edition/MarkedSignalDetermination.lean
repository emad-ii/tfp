import Edition.MeasuredJointLaw
import Edition.MarkedHardRows
import Edition.SignalSlice
import Edition.CountedHistories
set_option genInjectivity false

namespace Edition.MarkedSignalDetermination
open Probability OperationalProduct
open OperationalReadout (Events Raw)
open OperationalJoin (OrderLaws)
open ReadoutAccountingComposition (Mark Partition)
open Optimization RealKLExtension HardEvidenceProjection
open MeasuredJointLaw (Layout cells)
universe u v w
variable {S : Type u} {E : Type v} {K : Type w} {G : Grid S} {B : Events E} {f : S → S → S}
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable (A : Layout X Y) (cell : X×Y → E)
variable (cover : Partition B cell (cells A) B.top) (c : K) (b : Y)

abbrev row (k : K) := MarkedAccounting.counts R rows cell k
abbrev selected (b : Y) := ProjectedPosterior.signal (X:=X) b
abbrev exactAt (k : K) := MarkedHardRows.ExactRow (G:=G) (cells A) (fun i => R.read k (cell i))

include O P F D cover in
omit [DecidableEq X] [DecidableEq Y] in
theorem row_exact (k : K) : exactAt R A cell k (row R rows cell k) :=
  MarkedHardRows.source_row C O P R rows F D cell (cells A) k cover

include C O P F D in
omit [DecidableEq X] [DecidableEq Y] in
/-- The native encoder reads arbitrary typed histories in the original reader.
Different descriptions of the same cell and context have the same count. -/
theorem history_count {k : K} {i : X×Y} (program : History R k (cell i)) :
    CountedHistories.run R rows program = row R rows cell k i :=
  CountedHistories.run_read R rows C O P F D program

variable (z : Mark R c) (onMark : Partition B cell ((cells A).filter (selected (X:=X) b)) z.val)
include C O P F D cover onMark in
omit [DecidableEq X] in
theorem realized_iff_optimal (q : X×Y → Nat) :
    exactAt R A cell (R.after c z.val z.property) q ↔
    NormalizedOpt (cells A) (row R rows cell c) (Face (cells A) (selected b)) q := by
  let s := PresentedJoin.countedScale C O P R rows F D
  have h : 0<eventMass (cells A) (selected b) (row R rows cell c) :=
    (MarkedHardRows.marked_mass C O P R rows F D cell (cells A) (selected b) c z onMark).symm ▸ s.live c _ z.property
  exact (MarkedHardRows.reached_rival_iff C O P R rows F D cell (cells A) (selected b) c z cover onMark q).trans
    (HardEvidenceProjection.optimizer_iff _ _ _ _ h).symm

abbrev observedPrior := MeasuredJointLaw.prior A (row R rows cell c) (row_exact C O P R rows F D A cell cover c).1
abbrev observedChannel := MeasuredJointLaw.channel A (row R rows cell c)

include onMark in
theorem mark_positive :
    0 < (FiniteBayes.push (observedPrior C O P R rows F D A cell cover c)
        (observedChannel R rows A cell c)).mass b := by
  let s := PresentedJoin.countedScale C O P R rows F D
  let p := observedPrior C O P R rows F D A cell cover c
  let k := observedChannel R rows A cell c
  have raw := MarkedHardRows.marked_mass C O P R rows F D cell (cells A) (selected b) c z onMark
  have pos : 0<eventMass (cells A) (selected b) (row R rows cell c) := raw.symm ▸ s.live c _ z.property
  have cross := MeasuredJointLaw.calibrated_signal A (row R rows cell c)
    (row_exact C O P R rows F D A cell cover c).1 b
  have h := cross ▸ Nat.mul_pos pos (FiniteBayes.push p k).positive
  cases eq : (FiniteBayes.push p k).mass b with
  | succ j => exact Nat.zero_lt_succ j
  | zero =>
    change 0<sumMass (cells A) (row R rows cell c)*(FiniteBayes.push p k).mass b at h
    rw [eq,Nat.mul_zero] at h
    exact False.elim (Nat.lt_irrefl 0 h)

theorem reached_iff_bayes (q : X×Y → Nat) :
    exactAt R A cell (R.after c z.val z.property) q ↔
    SignalSlice.posteriorCells (observedPrior C O P R rows F D A cell cover c)
      (observedChannel R rows A cell c) b (mark_positive C O P R rows F D A cell cover c b z onMark) q := by
  apply (realized_iff_optimal C O P R rows F D A cell cover c b z onMark q).trans
  exact SignalSlice.optimizer_iff (observedPrior C O P R rows F D A cell cover c) (observedChannel R rows A cell c) b (row R rows cell c) q
    (MeasuredJointLaw.joint_same A _ (row_exact C O P R rows F D A cell cover c).1) _

/-- The original marked numerator and the original context's row denominator
determine this open bit test, including equality and the zero probe. -/
def markedCut (m n : Nat) : Prop := (rows.index c (R.read c z.val))^n*2^m < (rows.depth c+1)^n

include onMark in
theorem probe_agrees (m n : Nat) :
    SignalSlice.surpriseCut (observedPrior C O P R rows F D A cell cover c)
      (observedChannel R rows A cell c) b m n ↔ markedCut R rows c z m n := by
  let s := PresentedJoin.countedScale C O P R rows F D
  let p := observedPrior C O P R rows F D A cell cover c
  let k := observedChannel R rows A cell c
  let mass := (FiniteBayes.push p k).mass b
  let denom := (FiniteBayes.push p k).scale
  let measured := rows.index c (R.read c z.val)
  let ticks := rows.depth c+1
  have sm : eventMass (cells A) (selected b) (row R rows cell c)=measured :=
    MarkedHardRows.marked_mass C O P R rows F D cell (cells A) (selected b) c z onMark
  have st : sumMass (cells A) (row R rows cell c)=ticks :=
    (MarkedHardPartition.top_total s c cell (cells A) cover).trans (MarkedAccounting.atTop R C rows c)
  have eq := SignalSlice.signal_fraction p k b (row R rows cell c)
    (MeasuredJointLaw.joint_same A _ (row_exact C O P R rows F D A cell cover c).1)
  change denom*eventMass (cells A) (selected b) (row R rows cell c)=sumMass (cells A) (row R rows cell c)*mass at eq
  rw [sm,st] at eq
  have bm : mass ≤ denom := by
    change (FiniteBayes.push p k).mass b ≤ (FiniteBayes.push p k).scale
    rw [← ProjectedPosterior.event_marginal,← SignalSlice.joint_scale]
    exact event_le_total _ _ _
  let v : PointScore.Mass := ⟨mass,denom,mark_positive C O P R rows F D A cell cover c b z onMark,bm⟩
  let w : PointScore.Mass := ⟨measured,ticks,s.live c _ z.property,(rows.represents c _ (.inr ⟨z.val,rfl⟩)).1⟩
  exact ⟨LogOrder.cut_mono v w (Nat.le_of_eq eq) m n,LogOrder.cut_mono w v (Nat.le_of_eq eq.symm) m n⟩

include onMark in
/-- A candidate gives the actual measured refined readings iff the actual
native evaluator on that candidate and the original prior returns a finite
value whose probes are precisely the measured event surprise. -/
theorem finite_core (q : X×Y → Nat) :
    (∃ face : Face (cells A) (selected b) q, ∃ v : RationalKL.BitValue,
      RationalKL.evaluate (cells A) q (row R rows cell c) face.1
        (row_exact C O P R rows F D A cell cover c).1 = some v ∧
      ∀ m n, LogOrder.lowerCut v m n ↔ markedCut R rows c z m n) ↔
      exactAt R A cell (R.after c z.val z.property) q := by
  let p := observedPrior C O P R rows F D A cell cover c
  let k := observedChannel R rows A cell c
  have h := SignalSlice.minimum_report_iff p k b _ q
    (MeasuredJointLaw.joint_same A _ (row_exact C O P R rows F D A cell cover c).1)
    (mark_positive C O P R rows F D A cell cover c b z onMark)
  apply Iff.trans ?_ (h.trans (reached_iff_bayes C O P R rows F D A cell cover c b z onMark q).symm)
  constructor
  · rintro ⟨face,v,returned,probes⟩
    exact ⟨face,v,returned,fun m n => (probes m n).trans (probe_agrees C O P R rows F D A cell cover c b z onMark m n).symm⟩
  · rintro ⟨face,v,returned,probes⟩
    exact ⟨face,v,returned,fun m n => (probes m n).trans (probe_agrees C O P R rows F D A cell cover c b z onMark m n)⟩

include C O P F D cover onMark in
omit [DecidableEq X] in
theorem counting_maxent (uniform : sameLaw (cells A) (row R rows cell c) (fun _ => 1))
    (q : X×Y → Nat) :
    NormalizedMax (cells A) (Face (cells A) (selected b)) q ↔ exactAt R A cell (R.after c z.val z.property) q := by
  have len : 0 < (cells A).length := (counting_reference_total (cells A)) ▸ uniform.2.1
  exact (normalized_counting_opt_iff _ _ _ (fun _ h => h.1) len).symm.trans
    ((normalized_opt_same_reference _ _ _ _ _ uniform).symm.trans
      (realized_iff_optimal C O P R rows F D A cell cover c b z onMark q).symm)

end Edition.MarkedSignalDetermination
#print axioms Edition.MarkedSignalDetermination.finite_core
#print axioms Edition.MarkedSignalDetermination.realized_iff_optimal
#print axioms Edition.MarkedSignalDetermination.reached_iff_bayes
#print axioms Edition.MarkedSignalDetermination.history_count
#print axioms Edition.MarkedSignalDetermination.counting_maxent
