import Edition.MarkedSignalDetermination
import PositiveLogScore
set_option genInjectivity false
namespace Edition.AnalyticMarkedSignal
open Probability OperationalProduct Optimization RealKLExtension HardEvidenceProjection
open OperationalReadout (Events Raw)
open OperationalJoin (OrderLaws)
open ReadoutAccountingComposition (Mark Partition)
open MeasuredJointLaw (Layout cells)
open MarkedSignalDetermination

/-- A numerical signed comparison at every positive rational resolution. The
logarithm on the right is independently bisected using integer powers. -/
theorem all_signed (value : RationalKL.BitValue) (x : PointScore.Mass) :
    (∀ m n, LogOrder.lowerCut value m n ↔ LogOrder.cut x m n) ↔
    ∀ u v n, 0<n → (PositiveLogScore.signedLower value u v n ↔
      PositiveLog.lower (PositiveLogScore.reciprocalInput x) u v n) := by
  let ref : RationalKL.BitValue := ⟨1,Nat.zero_lt_one,LogReal.minusLogTwo x⟩
  have fixed (m n : Nat) : LogOrder.lowerCut ref m n ↔ LogOrder.cut x m n := by
    have h := LogOrder.bracket_cut_iff x 1 Nat.zero_lt_one m n
    rw [Nat.mul_one] at h
    exact h
  have signed (u v n : Nat) (hn : 0<n) :
      PositiveLogScore.signedLower ref u v n ↔ PositiveLog.lower (PositiveLogScore.reciprocalInput x) u v n := by
    have h := PositiveLogScore.signed_bracket x 1 Nat.zero_lt_one u v n hn
    rw [Nat.mul_one,Nat.mul_one] at h
    exact h
  constructor
  · intro eq u v n hn
    apply Iff.trans ?_ (signed u v n hn)
    unfold PositiveLogScore.signedLower
    by_cases neg : u<v
    · rw [ite_eq_left neg,ite_eq_left neg]
    · rw [ite_eq_right neg,ite_eq_right neg]
      exact (eq _ _).trans (fixed _ _).symm
  · intro h m n
    cases n with
    | zero =>
      refine ⟨fun ⟨k,bad⟩ => ?_,fun bad => ?_⟩
      · rw [Nat.zero_mul] at bad;exact False.elim (Nat.not_lt_zero _ bad)
      · change 1*2^m<1 at bad
        exact False.elim (Nat.not_lt_of_ge ((Nat.one_mul (2^m)).symm ▸ Nat.pow_pos (by decide : 0<2)) bad)
    | succ k =>
      have a := (h m 0 (k+1) (Nat.zero_lt_succ k)).trans (signed m 0 (k+1) (Nat.zero_lt_succ k)).symm
      unfold PositiveLogScore.signedLower at a
      rw [ite_eq_right (Nat.not_lt_zero _),ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero] at a
      exact a.trans (fixed _ _)

universe u v w
variable {S : Type u} {E : Type v} {K : Type w} {G : Grid S} {B : Events E} {f : S → S → S}
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable (A : Layout X Y) (cell : X×Y → E)
variable (cover : Partition B cell (cells A) B.top) (c : K) (b : Y)
variable (z : Mark R c) (onMark : Partition B cell ((cells A).filter (selected (X:=X) b)) z.val)

def markedMass : PointScore.Mass :=
  ⟨rows.index c (R.read c z.val),rows.depth c+1,MarkedAccounting.liveIndex R rows c z.val z.property,
    (rows.represents c _ (.inr ⟨z.val,rfl⟩)).1⟩

private theorem reverse {I : Type} {L : List I} {a b : I → Nat} (h : sameLaw L a b) : sameLaw L b a :=
  ⟨h.2.1,h.1,fun i hi => (h.2.2 i hi).symm⟩

omit [DecidableEq Y] in
/-- Every count presentation of the original readings, including a history
program using different leaves, has the same normalized reconstructed joint. -/
theorem same_joint (p : X×Y → Nat) (observed : exactAt R A cell c p) :
    sameLaw (cells A) p (SignalSlice.joint (observedPrior C O P R rows F D A cell cover c)
      (observedChannel R rows A cell c)) := by
  let s := row R rows cell c
  let joint := MeasuredJointLaw.reconstructed A s (row_exact C O P R rows F D A cell cover c).1
  have src := row_exact C O P R rows F D A cell cover c
  have sj : sameLaw (cells A) s joint := MeasuredJointLaw.joint_same A s src.1
  have readJ := (MarkedHardRows.exactRow_iff C (cells A) _ s joint src).mpr (reverse sj)
  exact (MarkedHardRows.exactRow_iff C (cells A) _ joint p readJ).mp observed

include C O P F D cover onMark in
/-- Original readings are the entire test for the revision. The source input
representation and any candidate output representation may have unrelated
positive denominators. The log target depends only on the marked scalar. -/
theorem determination (p q : X×Y → Nat) (observed : exactAt R A cell c p) :
    (∃ face : Face (cells A) (selected b) q, ∃ value : RationalKL.BitValue,
      RationalKL.evaluate (cells A) q p face.1 observed.1 = some value ∧
      ∀ u v n, 0<n → (PositiveLogScore.signedLower value u v n ↔
          PositiveLog.lower (PositiveLogScore.reciprocalInput (markedMass R rows c z)) u v n)) ↔
    exactAt R A cell (R.after c z.val z.property) q := by
  let law := observedPrior C O P R rows F D A cell cover c
  let k := observedChannel R rows A cell c
  have base := SignalSlice.minimum_report_iff law k b p q (same_joint C O P R rows F D A cell cover c p observed)
    (mark_positive C O P R rows F D A cell cover c b z onMark)
  have target := base.trans (reached_iff_bayes C O P R rows F D A cell cover c b z onMark q).symm
  apply Iff.trans ?_ target
  constructor
  · rintro ⟨face,value,ev,logs⟩
    have probes := (all_signed value (markedMass R rows c z)).mpr logs
    exact ⟨face,value,ev,fun m n => (probes m n).trans (probe_agrees C O P R rows F D A cell cover c b z onMark m n).symm⟩
  · rintro ⟨face,value,ev,probes⟩
    exact ⟨face,value,ev,(all_signed value (markedMass R rows c z)).mp
      (fun m n => (probes m n).trans (probe_agrees C O P R rows F D A cell cover c b z onMark m n))⟩

include C O P F D cover in
omit [DecidableEq X] [DecidableEq Y] in
theorem history_source (history : ∀ i, History R c (cell i)) :
    exactAt R A cell c (fun i => CountedHistories.run R rows (history i)) := by
  let s := row R rows cell c
  let r := fun i => CountedHistories.run R rows (history i)
  have eq (i) : r i = s i := history_count C O P R rows F D cell (history i)
  have total (L : List (X×Y)) : sumMass L r=sumMass L s := by
    induction L with
    | nil => rfl
    | cons i xs ih => exact (congrArg (· + sumMass xs r) (eq i)).trans (congrArg (s i + ·) ih)
  have orig := row_exact C O P R rows F D A cell cover c
  refine ⟨(total _).symm ▸ orig.1,fun i hi => ?_⟩
  change R.read c (cell i)=SourceApproximation.point G (r i) (sumMass (cells A) r)
  rw [eq,total]
  exact orig.2 i hi

include C O P F D cover onMark in
theorem from_histories (history : ∀ i, History R c (cell i)) (q : X×Y → Nat) :
    let p := fun i => CountedHistories.run R rows (history i)
    (∃ face : Face (cells A) (selected b) q, ∃ value : RationalKL.BitValue,
      RationalKL.evaluate (cells A) q p face.1 (history_source C O P R rows F D A cell cover c history).1 = some value ∧
      ∀ u v n, 0<n → (PositiveLogScore.signedLower value u v n ↔
          PositiveLog.lower (PositiveLogScore.reciprocalInput (markedMass R rows c z)) u v n)) ↔
    exactAt R A cell (R.after c z.val z.property) q :=
  determination C O P R rows F D A cell cover c b z onMark _ q (history_source C O P R rows F D A cell cover c history)

end Edition.AnalyticMarkedSignal
#print axioms Edition.AnalyticMarkedSignal.all_signed
#print axioms Edition.AnalyticMarkedSignal.same_joint
#print axioms Edition.AnalyticMarkedSignal.determination
#print axioms Edition.AnalyticMarkedSignal.history_source
#print axioms Edition.AnalyticMarkedSignal.from_histories
