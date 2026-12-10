import Edition.CountedHistories
set_option genInjectivity false

namespace Edition.HistoryOptimizer
open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Mark Partition)
open PresentedJoin
open Optimization
universe u v w

private theorem total_agrees {X : Type} (xs : List X) {q r : X → Nat}
    (h : ∀ i, q i = r i) : sumMass xs q = sumMass xs r := by
  induction xs with
  | nil => rfl
  | cons i xs tail => exact (congrArg (fun n => n + sumMass xs q) (h i)).trans (congrArg (fun n => r i + n) tail)

private theorem product_agrees {X : Type} (xs : List X) {p q r s : X → Nat}
    (h : ∀ i, p i = r i) (k : ∀ i, q i = s i) :
    weightProduct xs p q = weightProduct xs r s := by
  induction xs with
  | nil => rfl
  | cons i xs tail =>
    change q i ^ p i * _ = s i ^ r i * _
    rw [h i,k i,tail]

private theorem code_agrees {X : Type} (xs : List X) {p q r s : X → Nat}
    (h : ∀ i, p i = r i) (k : ∀ i, q i = s i) : cost xs p q = cost xs r s := by
  unfold cost
  rw [total_agrees xs h,total_agrees xs k,product_agrees xs h h,product_agrees xs h k]

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))
variable (rows : MarkedAccounting.Rows R)
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (cell : X → E)
variable (hist : (k : K) → (i : X) → History R k (cell i))
variable (cover : Partition B cell A.atoms B.top) (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))

/-- Evaluating histories uses only leaf readings, marked denominators and integer operations. -/
def output (c : K) (i : X) := CountedHistories.run R rows (hist c i)

include P F D in
theorem output_cost (k l : K) :
    cost A.atoms (output R rows cell hist k) (output R rows cell hist l) =
      cost A.atoms (MarkedAccounting.counts R rows cell k) (MarkedAccounting.counts R rows cell l) :=
  code_agrees _ (fun i => CountedHistories.run_read R rows C O P F D (hist k i))
    (fun i => CountedHistories.run_read R rows C O P F D (hist l i))

include P F D cover right in
/-- A finite list of integer score comparisons computes exactly which measured
refinements survive all competitors. The reverse direction includes every tie.
The conclusion records the original reader's actual row. -/
theorem computed_report (c : K) (menu : List (Mark R c)) (q : X → Nat) :
    (∃ z, z ∈ menu ∧ MarkedAccounting.counts R rows cell (R.after c z.val z.property) = q ∧
      ∀ y, y ∈ menu →
        let row := output R rows cell hist
        let u := row (R.after c z.val z.property)
        let v := row (R.after c y.val y.property)
        perMassBelow A.atoms u v (cost A.atoms u (row c)) (cost A.atoms v (row c))) ↔
      NormalizedOpt A.atoms (MarkedAccounting.counts R rows cell c) (MarkedAccounting.seen R rows cell c menu) q := by
  let row := output R rows cell hist
  let actual := MarkedAccounting.counts R rows cell
  have totals (k : K) : sumMass A.atoms (row k) = sumMass A.atoms (actual k) :=
    total_agrees _ (fun i => CountedHistories.run_read R rows C O P F D (hist k i))
  have agrees (a b : K) :
      perMassBelow A.atoms (row a) (row b) (cost A.atoms (row a) (row c)) (cost A.atoms (row b) (row c)) ↔
      perMassBelow A.atoms (actual a) (actual b) (cost A.atoms (actual a) (actual c)) (cost A.atoms (actual b) (actual c)) := by
    unfold perMassBelow
    change ((cost A.atoms (output R rows cell hist a) (output R rows cell hist c)).power _).below _ ↔ _
    rw [output_cost C O P R F D rows A cell hist a c, output_cost C O P R F D rows A cell hist b c,totals,totals]
  have finite (z : Mark R c) : (cost A.atoms (actual (R.after c z.val z.property)) (actual c)).finite := by
    let sc := countedScale C O P R rows F D
    have valid := ReadoutAccountingComposition.row_valid sc A cell cover (R.after c z.val z.property)
    have pos := (AccountingCode.sum_agrees A.atoms _).trans valid.2
    exact (cost_finite_iff _ _ _ (pos.symm ▸ valid.1)).mpr
      (fun i _ h => ReadoutAccountingComposition.posterior_dominated sc cell right c z i h)
  constructor
  · rintro ⟨z,hz,rfl,win⟩
    exact ⟨⟨z,hz,rfl⟩,finite z,fun _ ⟨y,hy,eq⟩ _ => eq ▸ (agrees _ _).mp (win y hy)⟩
  · rintro ⟨⟨z,hz,rfl⟩,_,win⟩
    exact ⟨z,hz,rfl,fun y hy => (agrees _ _).mpr (win (actual (R.after c y.val y.property)) ⟨y,hy,rfl⟩ (finite y))⟩

end Edition.HistoryOptimizer
#print axioms Edition.HistoryOptimizer.output_cost
#print axioms Edition.HistoryOptimizer.computed_report
