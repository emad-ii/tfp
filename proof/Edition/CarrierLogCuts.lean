import Edition.HistoryKLDetermination
set_option genInjectivity false

namespace Edition.CarrierLogCuts
open Probability OperationalProduct SourceApproximation
open OperationalReadout (Raw Events)
open OperationalJoin (OrderLaws)
universe u v w
variable {S : Type u} {E : Type v} {K : Type w} {G : Grid S} {B : Events E} {f : S → S → S}

def power (G : Grid S) (f : S → S → S) (x : S) : Nat → S
  | 0 => G.top
  | n+1 => f (power G f x n) x

private theorem point_mul (table : RationalProducts G f) {a b A B : Nat}
    (ha : a≤A) (hb : b≤B) (hA : 0<A) (hB : 0<B) :
    f (point G a A) (point G b B) = point G (a*b) (A*B) := by
  cases A with
  | zero => exact False.elim (Nat.lt_irrefl _ hA)
  | succ A =>
    cases B with
    | zero => exact False.elim (Nat.lt_irrefl _ hB)
    | succ B =>
      rw [←row_den]
      exact table A a B b ha hb

private theorem point_power (table : RationalProducts G f) {a A : Nat}
    (ha : a≤A) (hA : 0<A) (n : Nat) :
    power G f (point G a A) n = point G (a^n) (A^n) := by
  induction n with
  | zero => exact (G.last 0).symm
  | succ k ih =>
    change f (power G f (point G a A) k) (point G a A) = _
    rw [ih,Nat.pow_succ,Nat.pow_succ]
    exact point_mul table (Nat.pow_le_pow_left ha k) ha (Nat.pow_pos hA) hA

private theorem lift_point (C : MarkedOrder G) {a A t : Nat} (ha : a≤A) (hA : 0<A) (ht : 0<t) :
    point G a A=point G (a*t) (A*t) := by
  have cross : a*(A*t)=(a*t)*A := by rw [Arithmetic.mul_assoc,Nat.mul_comm t A]
  have right := Nat.mul_le_mul_right t ha
  apply C.antisymm
  · exact (marked_le C hA (Nat.mul_pos hA ht) ha right).mpr (Nat.le_of_eq cross)
  · exact (marked_le C (Nat.mul_pos hA ht) hA right ha).mpr (Nat.le_of_eq cross.symm)

private theorem point_lt (C : MarkedOrder G) {a b A B : Nat}
    (ha : a≤A) (hb : b≤B) (hA : 0<A) (hB : 0<B) :
    C.lt (point G a A) (point G b B) ↔ a*B<b*A := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun bad => C.incompatible h ((marked_le C hB hA hb ha).mpr bad)
  · intro h
    rw [lift_point C ha hA hB,lift_point C hb hB hA]
    have same : B*A=A*B := Nat.mul_comm _ _
    have top : b*A≤A*B := same ▸ Nat.mul_le_mul_right A hb
    rw [same]
    cases e : A*B with
    | zero => exact False.elim ((Nat.ne_of_gt (Nat.mul_pos hA hB)) e)
    | succ d => exact CalibratedContinuity.strictMark C d _ _ h (e ▸ top)

/-- Compare two positive source readings in the carrier itself, using its
own sequential product and its marked half. No real or logarithm occurs
in this observable. It also makes sense for readings without a row chart. -/
def compare (C : MarkedOrder G) (f : S → S → S) (x y : S) (u v n : Nat) : Prop :=
  let h := point G 1 2
  C.lt (f (power G f x n) (power G f h v)) (f (power G f y n) (power G f h u))

variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=K) B G.bottom G.top G.join f)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))

include C O P R F D in
/-- The intrinsic strict comparison is exactly the signed log-ratio probe
on every pair of positively represented source probabilities. -/
theorem ratio_probe {a b A B : Nat} (pa : 0<a) (pb : 0<b) (ha : a≤A) (hb : b≤B)
    (u v n : Nat) (hn : 0<n) :
    compare C f (point G a A) (point G b B) u v n ↔
      PositiveLog.lower ⟨b*A,a*B,Nat.mul_pos pb (Nat.lt_of_lt_of_le pa ha),
        Nat.mul_pos pa (Nat.lt_of_lt_of_le pb hb)⟩ u v n := by
  have t : RationalProducts G f :=
    WeakObservations.table (PresentedJoin.hullOrder C P) (PresentedJoin.hullLaws C O P)
      (PresentedJoin.liftedReader C P R) (PresentedJoin.hullPartial C O P)
      (WeakObservations.hullSections C O P F) (WeakObservations.hullJoint C O P R D)
  have hA := Nat.lt_of_lt_of_le pa ha
  have hB := Nat.lt_of_lt_of_le pb hb
  have unit : 1≤2 := by decide
  have two : 0<2 := by decide
  dsimp only [compare]
  rw [point_power t ha hA,point_power t hb hB,point_power t unit two,point_power t unit two,
    point_mul t (Nat.pow_le_pow_left ha n) (Nat.pow_le_pow_left unit v) (Nat.pow_pos hA) (Nat.pow_pos two),
    point_mul t (Nat.pow_le_pow_left hb n) (Nat.pow_le_pow_left unit u) (Nat.pow_pos hB) (Nat.pow_pos two)]
  apply (point_lt C (Nat.mul_le_mul (Nat.pow_le_pow_left ha n) (Nat.pow_le_pow_left unit v))
    (Nat.mul_le_mul (Nat.pow_le_pow_left hb n) (Nat.pow_le_pow_left unit u))
    (Nat.mul_pos (Nat.pow_pos hA) (Nat.pow_pos two)) (Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos two))).trans
  apply Iff.trans _ (PositiveLog.signed_power_cut _ _ _ _ hn).symm
  change (_ < _) ↔ 2^u*(a*B)^n < 2^v*(b*A)^n
  rw [Nat.one_pow,Nat.one_pow,Nat.mul_one,Nat.mul_one,PositiveLog.productPower,PositiveLog.productPower,
    ←Arithmetic.mul_assoc,←Arithmetic.mul_assoc,Nat.mul_comm (a^n*B^n),Nat.mul_comm (b^n*A^n)]

open MarkedSignalDetermination AnalyticMarkedSignal
open ReadoutAccountingComposition (Partition Mark)
open MeasuredJointLaw (Layout cells)
open Optimization HardEvidenceProjection

variable (rows : MarkedAccounting.Rows R)
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (A : Layout X Y) (cell : X×Y → E)
variable (cover : Partition B cell (cells A) B.top) (c : K) (b : Y)
variable (z : Mark R c) (part : Partition B cell ((cells A).filter (selected (X:=X) b)) z.val)

include O P F D in
theorem event_probe (u v n : Nat) (hn : 0<n) :
    compare C f (R.read c z.val) G.top u v n ↔
      PositiveLog.lower (PositiveLogScore.reciprocalInput (markedMass R rows c z)) u v n := by
  let a := rows.index c (R.read c z.val)
  let den := rows.depth c+1
  have rep := rows.represents c (R.read c z.val) (.inr ⟨z.val,rfl⟩)
  have live := MarkedAccounting.liveIndex R rows c z.val z.property
  have e : R.read c z.val=point G a den := rep.2
  have t : G.top=point G 1 1 := (G.last 0).symm
  rw [e,t]
  apply (ratio_probe C O P R F D live Nat.zero_lt_one rep.1 (Nat.le_refl 1) u v n hn).trans
  apply PositiveLog.same_ratio _ _ _ u v n hn
  change (1*den)*a=den*(a*1)
  rw [Nat.one_mul,Nat.mul_one]

private theorem original_ratio {I : Type} (q p : I → Nat) (i : I) (Q P : Nat)
    (a : 0<q i*P) (b : 0<p i*Q) :
    (CellLog.cell q p Q P i).num=q i*P ∧ (CellLog.cell q p Q P i).den=p i*Q := by
  dsimp only [CellLog.cell]
  cases qa : q i*P with
  | zero => exact False.elim ((Nat.ne_of_gt a) qa)
  | succ m =>
    cases pb : p i*Q with
    | zero => exact False.elim ((Nat.ne_of_gt b) pb)
    | succ k => exact ⟨rfl,rfl⟩

include O P F D in
omit [DecidableEq X] [DecidableEq Y] in
/-- The signed logarithm on each active cell is itself an observable in the
original order. The two arguments are the initial and reached readings of
that same cell. -/
theorem cell_probe {p q : X×Y → Nat} (src : exactAt R A cell c p)
    (dst : exactAt R A cell (R.after c z.val z.property) q)
    (i : X×Y) (hi : i∈cells A) (active : 0<q i) (initial : 0<p i)
    (u v n : Nat) (hn : 0<n) :
    compare C f (R.read c (cell i)) (R.read (R.after c z.val z.property) (cell i)) u v n ↔
      PositiveLog.lower (CellLog.cell q p (sumMass (cells A) q) (sumMass (cells A) p) i) u v n := by
  have l : R.read c (cell i)=point G (p i) (sumMass (cells A) p) := src.2 i hi
  have r : R.read (R.after c z.val z.property) (cell i)=point G (q i) (sumMass (cells A) q) := dst.2 i hi
  rw [l,r]
  apply (ratio_probe C O P R F D initial active (count_le p hi) (count_le q hi) u v n hn).trans
  apply PositiveLog.same_ratio _ _ _ u v n hn
  have h := original_ratio q p i _ _ (Nat.mul_pos active src.1) (Nat.mul_pos initial dst.1)
  rw [h.1,h.2]

include F D P O cover part rows in
/-- The central determination with every terminal threshold expressed only
using the original power comparisons to the marked half. -/
theorem history_determination (priorHistory : ∀ i, History R c (cell i)) (q : X×Y → Nat) :
    let p := fun i => CountedHistories.run R rows (priorHistory i)
    (Face (cells A) (selected b) q ∧ Supported (cells A) q p ∧ ∀ u v n, 0<n →
      (CellLog.meanCut (cells A) q p u v n ↔ compare C f (R.read c z.val) G.top u v n)) ↔
    exactAt R A cell (R.after c z.val z.property) q := by
  let p := fun i => CountedHistories.run R rows (priorHistory i)
  have chart := history_source C O P R rows F D A cell cover c priorHistory
  apply Iff.trans ?_ (HistoryKLDetermination.cell_log_determination C O P R rows F D A cell cover c b z part p q chart)
  exact ⟨fun ⟨h,s,l⟩ => ⟨h,s,fun u v n hn => (l u v n hn).trans (event_probe C O P R F D rows c z u v n hn)⟩,
    fun ⟨h,s,l⟩ => ⟨h,s,fun u v n hn => (l u v n hn).trans (event_probe C O P R F D rows c z u v n hn).symm⟩⟩

end Edition.CarrierLogCuts
#print axioms Edition.CarrierLogCuts.ratio_probe
#print axioms Edition.CarrierLogCuts.cell_probe
#print axioms Edition.CarrierLogCuts.event_probe
#print axioms Edition.CarrierLogCuts.history_determination
