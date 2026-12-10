import Edition.MarkedHardRows
set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.MarkedHardCharts
open Optimization RealKLExtension
open HardEvidenceProjection (restrict)
open MarkedHardRows (ExactRow)
open Probability OperationalProduct
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition Mark)
open OperationalJoin (OrderLaws)
open Edition.Arithmetic (mul_assoc)
universe u v w
variable {X : Type}

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem addTimes (a b c : Nat) : (a+b)*c=a*c+b*c := by rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem sumCross (L : List X) (p q : X → Nat) (P Q : Nat)
    (atCell : ∀ i∈L, P*q i=Q*p i) : P*sumMass L q=Q*sumMass L p := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change P*(q i+_) = Q*(p i+_)
    rw [Nat.mul_add,Nat.mul_add,atCell i (.head _),ih (fun j hj=>atCell j (.tail _ hj))]

theorem restrict_same (L : List X) (sel : X → Bool) (q p : X → Nat)
    (same : sameLaw L q p) (live : 0<eventMass L sel p) :
    sameLaw L (restrict sel q) (restrict sel p) := by
  let P := sumMass L p
  let Q := sumMass L q
  let M := eventMass L sel p
  let N := eventMass L sel q
  have hc (i : X) (hi : i∈L) : P*restrict sel q i=Q*restrict sel p i := by
    unfold restrict
    cases sel i
    · exact (Nat.mul_zero _).trans (Nat.mul_zero _).symm
    · exact same.2.2 i hi
  have sums : P*N=Q*M := sumCross L _ _ _ _ hc
  have pos : 0<N := by
    cases en : N with
    | zero => rw [en,Nat.mul_zero] at sums; exact False.elim (Nat.ne_of_gt (Nat.mul_pos same.1 live) sums.symm)
    | succ n => exact Nat.zero_lt_succ _
  refine ⟨pos,live,fun i hi => ?_⟩
  apply Nat.eq_of_mul_eq_mul_left same.2.1
  change P*(M*restrict sel q i)=P*(N*restrict sel p i)
  calc
    _ = M*(P*restrict sel q i) := lc _ _ _
    _ = M*(Q*restrict sel p i) := congrArg (M*·) (hc i hi)
    _ = (Q*M)*restrict sel p i := (lc _ _ _).trans (mul_assoc _ _ _).symm
    _ = _ := by rw [←sums,mul_assoc]

private theorem reverse {L : List X} {q p : X → Nat} (h : sameLaw L q p) : sameLaw L p q :=
  ⟨h.2.1,h.1,fun i hi => (h.2.2 i hi).symm⟩

private theorem compose {L : List X} {q p r : X → Nat} (a : sameLaw L q p) (b : sameLaw L p r) :
    sameLaw L q r := by
  let Q := sumMass L q
  let P := sumMass L p
  let R := sumMass L r
  refine ⟨a.1,b.2.1,fun i hi => ?_⟩
  apply Nat.eq_of_mul_eq_mul_left a.2.1
  change P*(R*q i)=P*(Q*r i)
  calc
    _ = R*(P*q i) := lc _ _ _
    _ = R*(Q*p i) := congrArg (R*·) (a.2.2 i hi)
    _ = Q*(R*p i) := lc _ _ _
    _ = Q*(P*r i) := congrArg (Q*·) (b.2.2 i hi)
    _ = _ := lc _ _ _

variable {S : Type u} {G : Grid S} {E : Type v} {T : Type w} {B : Events E} {f : S → S → S}
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=T) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))

include O P rows F D in
/-- The external observed-frequency tables may use completely different
replication factors for the original and reached observations. -/
theorem arbitrary_charts (cell : X → E) (L : List X) (sel : X → Bool) (c : T) (z : Mark R c)
    (cover : Partition B cell L B.top) (marked : Partition B cell (L.filter sel) z.val)
    (p q : X → Nat) (original : ExactRow (G:=G) L (fun i=>R.read c (cell i)) p) :
    ExactRow (G:=G) L (fun i=>R.read (R.after c z.val z.property) (cell i)) q ↔
      sameLaw L q (restrict sel p) := by
  let base := MarkedAccounting.counts R rows cell c
  have initial := (MarkedHardRows.exactRow_iff C L _ base p (MarkedHardRows.source_row C O P R rows F D cell L c cover)).mp original
  have on : 0<eventMass L sel base :=
    (MarkedHardRows.marked_mass C O P R rows F D cell L sel c z marked) ▸ MarkedAccounting.liveIndex R rows c z.val z.property
  have same := restrict_same L sel p base initial on
  apply (MarkedHardRows.reached_rival_iff C O P R rows F D cell L sel c z cover marked q).trans
  exact ⟨fun h => compose h (reverse same),fun h => compose h same⟩

end Edition.MarkedHardCharts

#print axioms Edition.MarkedHardCharts.restrict_same
#print axioms Edition.MarkedHardCharts.arbitrary_charts
