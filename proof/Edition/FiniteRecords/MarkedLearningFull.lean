import Edition.MeasuredJointLaw
import Edition.MarkedHardRows
import Edition.SignalSlice
import Edition.CountedHistories
import Edition.MarkedSignalDetermination
import Edition.FiniteRecords.SupportAudit
set_option genInjectivity false

namespace MarkedLearningFull
open Edition
open Edition.MarkedSignalDetermination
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

open NativeTree PosteriorWindow
open Edition.FiniteBayes (posterior)

variable (z : Mark R c)
variable (onMark : Partition B cell ((cells A).filter (selected (X:=X) b)) z.val)

abbrev markedLaw :=
  posterior (observedPrior C O P R rows F D A cell cover c)
    (observedChannel R rows A cell c) b (mark_positive C O P R rows F D A cell cover c b z onMark)

/-- One statement shares the original prior, observed channel and marked
event across the exact Bayes readout and the learning guarantee. The
sampling protocol is the finite product of the recovered channel row,
not a consequence about any unspecified future sequence. -/
theorem cascade_ends_in_finite_learning (truth : X)
    (positive : 0 < (markedLaw C O P R rows F D A cell cover c b z onMark).mass truth)
    (separated : ∀ j ∈ SupportAudit.activeSupport (markedLaw C O P R rows F D A cell cover c b z onMark), j ≠ truth →
      ∃ a ∈ (observedChannel R rows A cell c).support,
        (observedChannel R rows A cell c).weight truth a ≠
        (observedChannel R rows A cell c).weight j a)
    (lo hi N m : Nat) :
    let p := observedPrior C O P R rows F D A cell cover c
    let k := observedChannel R rows A cell c
    let live := mark_positive C O P R rows F D A cell cover c b z onMark
    let reached := posterior p k b live
    let ell := FiniteLearning.resolution k.scale
    let s := 2*ell
    let scaled := fun j a => s*k.weight j a
    let cap := s*k.scale
    let probe := fun j a => Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)
    (∀ q : X×Y → Nat, exactAt R A cell (R.after c z.val z.property) q ↔
      SignalSlice.posteriorCells p k b live q) ∧
    (∀ q : X×Y → Nat, exactAt R A cell (R.after c z.val z.property) q ↔
      NormalizedOpt (cells A) (row R rows cell c) (Face (cells A) (selected b)) q) ∧
    (sameLaw (cells A) (row R rows cell c) (fun _ => 1) → ∀ q : X×Y → Nat,
      NormalizedMax (cells A) (Face (cells A) (selected b)) q ↔
        exactAt R A cell (R.after c z.val z.property) q) ∧
    ∃ rivals, (SupportAudit.activeSupport reached).Perm (truth :: rivals) ∧
    (∀ history,
      sum (fun j => reached.mass j * likelihood (scaled j) history) reached.support =
        reached.mass truth * likelihood (scaled truth) history +
        sum (fun j => reached.mass j * likelihood (scaled j) history) rivals) ∧
    (∀ j ∈ rivals, sum (probe j) k.support < cap) ∧
    (lo*reached.mass truth)*delayedWeight k.support (scaled truth) cap
      (fromPrefix (posteriorAlarm scaled reached.mass truth rivals lo hi) m N []) ≤
      sum (fun j => (hi*reached.scale)*((sum (probe j) k.support)^N*cap^m)) rivals := by
  dsimp only
  exact ⟨reached_iff_bayes C O P R rows F D A cell cover c b z onMark,
    realized_iff_optimal C O P R rows F D A cell cover c b z onMark,
    counting_maxent C O P R rows F D A cell cover c b z onMark,
    SupportAudit.finite_learning_supported
      (observedPrior C O P R rows F D A cell cover c)
      (observedChannel R rows A cell c) b (mark_positive C O P R rows F D A cell cover c b z onMark)
      truth positive lo hi N m separated⟩

#print axioms cascade_ends_in_finite_learning
end MarkedLearningFull
