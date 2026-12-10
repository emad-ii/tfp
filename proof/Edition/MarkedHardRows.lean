import Edition.MarkedHardPartition
import Edition.WeakMeasuredScale
import Edition.SourceApproximation

set_option genInjectivity false
namespace Edition.MarkedHardRows
open Probability OperationalProduct
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Mark Partition)
open OperationalJoin (OrderLaws)
open Optimization RealKLExtension SourceApproximation
open HardEvidenceProjection (restrict)
universe u v w
variable {S : Type u} {G : Grid S} {X : Type}

/-- Every normalized count is the corresponding original source reading. -/
def ExactRow (L : List X) (read : X → S) (q : X → Nat) : Prop :=
  0<sumMass L q ∧ ∀ i∈L, read i=point G (q i) (sumMass L q)

/-- A second histogram realizes the same given readings precisely when its
normalized law agrees with an existing exact row. -/
theorem exactRow_iff (C : MarkedOrder G) (L : List X) (read : X → S) (p q : X → Nat)
    (source : ExactRow (G:=G) L read p) : ExactRow (G:=G) L read q ↔ sameLaw L q p := by
  constructor
  · intro h
    refine ⟨h.1,source.1,fun i hi => ?_⟩
    have same := (h.2 i hi).symm.trans (source.2 i hi)
    have cross := Nat.le_antisymm
      ((marked_le C h.1 source.1 (count_le q hi) (count_le p hi)).mp (same ▸ C.refl _))
      ((marked_le C source.1 h.1 (count_le p hi) (count_le q hi)).mp (same ▸ C.refl _))
    exact (Nat.mul_comm _ _).trans (cross.trans (Nat.mul_comm _ _))
  · intro h
    refine ⟨h.1,fun i hi => (source.2 i hi).trans ?_⟩
    have cross := (Nat.mul_comm _ _).trans ((h.2.2 i hi).trans (Nat.mul_comm _ _))
    exact C.antisymm ((marked_le C h.2.1 h.1 (count_le p hi) (count_le q hi)).mpr (Nat.le_of_eq cross.symm))
      ((marked_le C h.1 h.2.1 (count_le q hi) (count_le p hi)).mpr (Nat.le_of_eq cross))

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable (cell : X → E) (L : List X) (sel : X → Bool)

include C O P F D

private theorem read_total (c : K) (cover : Partition B cell L B.top) :
    sumMass L (MarkedAccounting.counts R rows cell c)=rows.depth c+1 := by
  let s := PresentedJoin.countedScale C O P R rows F D
  have part : ∀ {A : List X} {a}, Partition B cell A a →
      sumMass A (MarkedAccounting.counts R rows cell c)=rows.index c (R.read c a) := by
    intro A a t
    induction t with
    | one _ => exact Nat.add_zero _
    | cons i tail dis ih =>
      exact (congrArg (rows.index c (R.read c (cell i))+·) ih).trans (s.add c _ _ (R.disjointRead c _ _ dis)).symm
  exact (part cover).trans ((congrArg (rows.index c) (R.topRead c)).trans (MarkedAccounting.atTop R C rows c))

theorem source_row (c : K) (cover : Partition B cell L B.top) :
    ExactRow (G:=G) L (fun i=>R.read c (cell i)) (MarkedAccounting.counts R rows cell c) := by
  have total := read_total C O P R rows F D cell L c cover
  refine ⟨total ▸ Nat.zero_lt_succ _,fun i _ => ?_⟩
  rw [total]
  exact (rows.represents c _ (.inr ⟨cell i,rfl⟩)).2

theorem marked_mass (c : K) (z : Mark R c) (marked : Partition B cell (L.filter sel) z.val) :
    eventMass L sel (MarkedAccounting.counts R rows cell c)=rows.index c (R.read c z.val) :=
  MarkedHardPartition.eventMass_eq (PresentedJoin.countedScale C O P R rows F D) c cell L sel marked

theorem reached_sameLaw (c : K) (z : Mark R c) (cover : Partition B cell L B.top)
    (marked : Partition B cell (L.filter sel) z.val) :
    sameLaw L (MarkedAccounting.counts R rows cell (R.after c z.val z.property))
      (restrict sel (MarkedAccounting.counts R rows cell c)) :=
  MarkedHardPartition.reached_sameLaw (PresentedJoin.countedScale C O P R rows F D) c z cell L sel cover marked

omit C O P F D in
private theorem reverse_same {p q : X → Nat} (h : sameLaw L p q) : sameLaw L q p :=
  ⟨h.2.1,h.1,fun i hi => (h.2.2 i hi).symm⟩

/-- Restricting the concrete prior row reconstructs all reached readings on
the same original cells, including every zero outside the marked event. -/
theorem reached_exact (c : K) (z : Mark R c) (cover : Partition B cell L B.top)
    (marked : Partition B cell (L.filter sel) z.val) :
    ExactRow (G:=G) L (fun i=>R.read (R.after c z.val z.property) (cell i))
      (restrict sel (MarkedAccounting.counts R rows cell c)) :=
  (exactRow_iff C _ _ _ _ (source_row C O P R rows F D cell L _ cover)).mpr
    (reverse_same L (reached_sameLaw C O P R rows F D cell L sel c z cover marked))

theorem reached_rival_iff (c : K) (z : Mark R c) (cover : Partition B cell L B.top)
    (marked : Partition B cell (L.filter sel) z.val) (q : X → Nat) :
    ExactRow (G:=G) L (fun i=>R.read (R.after c z.val z.property) (cell i)) q ↔
      sameLaw L q (restrict sel (MarkedAccounting.counts R rows cell c)) :=
  exactRow_iff C _ _ _ _ (reached_exact C O P R rows F D cell L sel c z cover marked)

end Edition.MarkedHardRows

#print axioms Edition.MarkedHardRows.exactRow_iff
#print axioms Edition.MarkedHardRows.source_row
#print axioms Edition.MarkedHardRows.marked_mass
#print axioms Edition.MarkedHardRows.reached_sameLaw
#print axioms Edition.MarkedHardRows.reached_exact
#print axioms Edition.MarkedHardRows.reached_rival_iff
