import Edition.AnalyticMarkedSignal
import CellSumCut
set_option genInjectivity false

namespace Edition.HistoryKLDetermination
open Probability OperationalProduct Optimization RealKLExtension HardEvidenceProjection
open OperationalReadout (Events Raw)
open OperationalJoin (OrderLaws)
open ReadoutAccountingComposition (Mark Partition)
open MeasuredJointLaw (Layout cells)
open MarkedSignalDetermination
open AnalyticMarkedSignal
universe u v w
variable {S : Type u} {E : Type v} {K : Type w} {G : Grid S} {B : Events E} {f : S → S → S}
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable (A : Layout X Y) (cell : X×Y → E)
variable (cover : Partition B cell (cells A) B.top) (c : K) (b : Y)
variable (z : Mark R c) (onMark : Partition B cell ((cells A).filter (selected (X:=X) b)) z.val)

include C O P F D cover onMark in
/-- The entire set of realizing reached charts is the finite positive-mass
signal face at the measured event surprise. The tests on the left sum the
cell logarithms independently and use the very same pre-observation chart. -/
theorem cell_log_determination (p q : X×Y → Nat) (source : exactAt R A cell c p) :
    (Face (cells A) (selected b) q ∧ Supported (cells A) q p ∧
      ∀ u v n, 0<n → (CellLog.meanCut (cells A) q p u v n ↔
        PositiveLog.lower (PositiveLogScore.reciprocalInput (markedMass R rows c z)) u v n)) ↔
    exactAt R A cell (R.after c z.val z.property) q := by
  apply Iff.trans ?_ (determination C O P R rows F D A cell cover c b z onMark p q source)
  constructor
  · rintro ⟨face,sup,hits⟩
    have fin := (cost_finite_iff (cells A) q p face.1).mpr sup
    refine ⟨face,RationalKL.finiteValue (cells A) q p face.1 source.1 fin,dite_eq_left fin,?_⟩
    intro u v n hn
    exact (CellLog.signed_sum_iff _ q p face.1 source.1 sup u v n hn).trans (hits u v n hn)
  · rintro ⟨face,val,ev,hits⟩
    have sup := (RationalKL.finite_iff_support (cells A) q p face.1 source.1).mp ⟨val,ev⟩
    have fin := (cost_finite_iff (cells A) q p face.1).mpr sup
    have ret : RationalKL.evaluate (cells A) q p face.1 source.1 =
        some (RationalKL.finiteValue (cells A) q p face.1 source.1 fin) := dite_eq_left fin
    have eq := Option.some.inj (ret.symm.trans ev)
    refine ⟨face,sup,fun u v n hn => ?_⟩
    exact (CellLog.signed_sum_iff _ q p face.1 source.1 sup u v n hn).symm.trans (eq.symm ▸ hits u v n hn)

include onMark in
/-- Every pair of typed prior and reached histories produces a finite native
score. Its cuts are both the independent cell sum and the observed event
surprise. All three are evaluated on the original reader. -/
theorem programs_attain (priorHistory : ∀ i, History R c (cell i))
    (reachedHistory : ∀ i, History R (R.after c z.val z.property) (cell i)) :
    let p := fun i => CountedHistories.run R rows (priorHistory i)
    let q := fun i => CountedHistories.run R rows (reachedHistory i)
    ∃ face : Face (cells A) (selected b) q, ∃ value : RationalKL.BitValue,
      RationalKL.evaluate (cells A) q p face.1 (history_source C O P R rows F D A cell cover c priorHistory).1 = some value ∧
      ∀ u v n, 0<n →
        (PositiveLogScore.signedLower value u v n ↔ CellLog.meanCut (cells A) q p u v n) ∧
        (CellLog.meanCut (cells A) q p u v n ↔
          PositiveLog.lower (PositiveLogScore.reciprocalInput (markedMass R rows c z)) u v n) := by
  let p := fun i => CountedHistories.run R rows (priorHistory i)
  let q := fun i => CountedHistories.run R rows (reachedHistory i)
  have src := history_source C O P R rows F D A cell cover c priorHistory
  have dst := history_source C O P R rows F D A cell cover _ reachedHistory
  obtain ⟨face,sup,logs⟩ := (cell_log_determination C O P R rows F D A cell cover c b z onMark p q src).mpr dst
  have fin := (cost_finite_iff (cells A) q p face.1).mpr sup
  exact ⟨face,RationalKL.finiteValue _ q p face.1 src.1 fin,dite_eq_left fin,fun u v n hn =>
    ⟨CellLog.signed_sum_iff _ q p face.1 src.1 sup u v n hn,logs u v n hn⟩⟩

include C O P rows F D cover in
/-- A bottom reading has no reached context. Every feasible candidate against
any source chart then returns the native infinite branch. -/
theorem null_signal (a : E) (null : R.read c a=G.bottom)
    (part : Partition B cell ((cells A).filter (selected (X:=X) b)) a)
    (p : X×Y → Nat) (source : exactAt R A cell c p) :
    (∀ q (face : Face (cells A) (selected b) q),
      RationalKL.evaluate (cells A) q p face.1 source.1 = none) ∧
    ¬ ∃ q, NormalizedOpt (cells A) p (Face (cells A) (selected b)) q := by
  let s := PresentedJoin.countedScale C O P R rows F D
  let law := observedPrior C O P R rows F D A cell cover c
  let k := observedChannel R rows A cell c
  have h := MarkedHardPartition.eventMass_eq s c cell (cells A) (selected b) part
  change eventMass (cells A) (selected b) (row R rows cell c)=rows.index c (R.read c a) at h
  rw [null,MarkedAccounting.atNull R C rows c] at h
  have frac := MeasuredJointLaw.calibrated_signal A (row R rows cell c)
    (row_exact C O P R rows F D A cell cover c).1 b
  change eventMass (cells A) (selected b) (row R rows cell c)*(FiniteBayes.push law k).scale=
    sumMass (cells A) (row R rows cell c)*(FiniteBayes.push law k).mass b at frac
  rw [h,Nat.zero_mul] at frac
  have zero : (FiniteBayes.push law k).mass b=0 := by
    cases eq : (FiniteBayes.push law k).mass b with
    | zero => rfl
    | succ j =>
      exact False.elim ((Nat.ne_of_gt (Nat.mul_pos (row_exact C O P R rows F D A cell cover c).1
        (eq.symm ▸ Nat.zero_lt_succ j))) frac.symm)
  exact SignalSlice.null_report law k b p (same_joint C O P R rows F D A cell cover c p source) zero

end Edition.HistoryKLDetermination
#print axioms Edition.HistoryKLDetermination.cell_log_determination
#print axioms Edition.HistoryKLDetermination.programs_attain
#print axioms Edition.HistoryKLDetermination.null_signal
