import Edition.ArithmeticProduct
import Edition.RationalSection
import Edition.ReadoutAccountingComposition

/-! The rationality assumption names only common-row coordinates of realized
readings and bottom. Integer addition, multiplication and positivity of those
coordinates are conclusions. The Boolean comparison uses one marked context,
its actual refined contexts, and its original event partition. -/
set_option genInjectivity false
namespace Edition.MarkedAccounting
open Probability OperationalJoin OperationalReadout OperationalProduct
open ReadoutAccountingComposition
universe u v w
variable {S : Type u} {G : Grid S} {E : Type v} {T : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := T) B G.bottom G.top G.join f)

/-- Each context has one rational row. The index function is unrestricted away
from bottom and the actual readings. No arithmetic or order law is a field. -/
structure Rows (R : Raw (K := T) B G.bottom G.top G.join f) where
  depth : T → Nat
  index : T → S → Nat
  represents : ∀ c v, (v = G.bottom ∨ ∃ a, R.read c a = v) →
    index c v ≤ depth c+1 ∧ v = G.mark (depth c) (index c v)

variable (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C) (rows : Rows R)

include C in
private theorem crossOfMarkEq {d i e j : Nat} (hi : i ≤ d+1) (hj : j ≤ e+1)
    (eq : G.mark d i = G.mark e j) : i*(e+1) = j*(d+1) := by
  have a : C.le (G.mark d i) (G.mark e j) := eq ▸ C.refl _
  have b : C.le (G.mark e j) (G.mark d i) := eq ▸ C.refl _
  exact Nat.le_antisymm ((C.markedOrder _ _ _ _ hi hj).mp a) ((C.markedOrder _ _ _ _ hj hi).mp b)

include C in
private theorem rowIndex {d i j : Nat} (hi : i ≤ d+1) (hj : j ≤ d+1)
    (eq : G.mark d i = G.mark d j) : i = j :=
  Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ d) (crossOfMarkEq C hi hj eq)

private theorem pairCongr {X Y Z : Sort _} (f : X → Y → Z) {x a : X} {y b : Y}
    (h : x = a) (k : y = b) : f x y = f a b := (congrArg (fun t => f t y) h).trans (congrArg (f a) k)

private theorem atRead (c : T) (a : E) :
    rows.index c (R.read c a) ≤ rows.depth c+1 ∧
      R.read c a = G.mark (rows.depth c) (rows.index c (R.read c a)) :=
  rows.represents c (R.read c a) (Or.inr ⟨a,rfl⟩)

include C in
theorem atTop (c : T) : rows.index c G.top = rows.depth c+1 := by
  obtain ⟨hi,eq⟩ := rows.represents c G.top (Or.inr ⟨B.top,R.topRead c⟩)
  exact rowIndex C hi (Nat.le_refl _) (eq.symm.trans (G.last _).symm)

include C in
theorem atNull (c : T) : rows.index c G.bottom = 0 := by
  obtain ⟨hi,eq⟩ := rows.represents c G.bottom (Or.inl rfl)
  exact rowIndex C hi (Nat.zero_le _) (eq.symm.trans (G.first _).symm)

theorem liveIndex (c : T) (a : E) (live : R.read c a ≠ G.bottom) :
    0 < rows.index c (R.read c a) := by
  have observed := (atRead R rows c a).2
  cases h : rows.index c (R.read c a) with
  | zero => exact (live (observed.trans ((congrArg (G.mark _) h).trans (G.first _)))).elim
  | succ k => exact Nat.zero_lt_succ _

include C O J in
theorem addition (c : T) (a b : E) (h : G.join (R.read c a) (R.read c b) (R.read c (B.union a b))) :
    rows.index c (R.read c (B.union a b)) = rows.index c (R.read c a) + rows.index c (R.read c b) := by
  obtain ⟨ha,ea⟩ := atRead R rows c a
  obtain ⟨hb,eb⟩ := atRead R rows c b
  obtain ⟨hu,eu⟩ := atRead R rows c (B.union a b)
  have grid := (pairCongr (fun x y => G.join x y (R.read c (B.union a b))) ea eb).mp h
  have cap := J.cap ha hb ⟨_,grid⟩
  exact rowIndex C hu cap (eu.symm.trans (functional C O J grid (J.insert cap)))

variable (F : Sections C O f) (D : JointReadings R (topology C O))

include C in
theorem multiplicationOfTable (table : RationalProducts G f) (c : T) (a : E) (h : R.read c a ≠ G.bottom) (b : E) :
    let t := R.after c a h
    rows.index c (f (R.read c a) (R.read t b)) * rows.index t G.top =
      rows.index c (R.read c a) * rows.index t (R.read t b) := by
  intro t
  let d := rows.depth c
  let e := rows.depth t
  let i := rows.index c (R.read c a)
  let j := rows.index t (R.read t b)
  let k := rows.index c (R.read c (B.meet a b))
  obtain ⟨hi,ei⟩ := atRead R rows c a
  obtain ⟨hj,ej⟩ := atRead R rows t b
  obtain ⟨hk,ek⟩ := atRead R rows c (B.meet a b)
  have result : G.mark d k = G.mark (d*(e+1)+e) (i*j) :=
    ek.symm.trans ((R.meetRead c a b h).trans ((pairCongr f ei ej).trans
      (table d i e j hi hj)))
  have len : (d*(e+1)+e)+1 = (d+1)*(e+1) := by rw [Nat.succ_mul,Nat.add_assoc]
  have cross := crossOfMarkEq C hk (len.symm ▸ Nat.mul_le_mul hi hj) result
  change k*((d*(e+1)+e)+1) = (i*j)*(d+1) at cross
  rw [len, Nat.mul_comm (d+1) (e+1), ← Arithmetic.mul_assoc] at cross
  rw [← R.meetRead c a b h, atTop R C rows t]
  exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ d) cross

include J F D in
theorem multiplication (c : T) (a : E) (h : R.read c a ≠ G.bottom) (b : E) :
    let t := R.after c a h
    rows.index c (f (R.read c a) (R.read t b)) * rows.index t G.top =
      rows.index c (R.read c a) * rows.index t (R.read t b) :=
  multiplicationOfTable R C rows (RationalSection.actual_table C O J R F D) c a h b

/-- Construct the entire finite scale from the marked reader. -/
def measuredScale : ReadoutAccountingComposition.Scale R where
  units := rows.index
  null := atNull R C rows
  topPos := fun c => (atTop R C rows c).symm ▸ Nat.zero_lt_succ _
  live := liveIndex R rows
  add := addition R C O J rows
  mul := multiplication R C O J rows F D

variable {X : Type} [DecidableEq X] (alphabet : Accounting.Alphabet X) (cell : X → E)
variable (cover : Partition B cell alphabet.atoms B.top)
variable (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))

/-- Direct integer row of the named observed cells. -/
def counts (c : T) (x : X) : Nat := rows.index c (R.read c (cell x))

/-- Feasible rows are exactly the observed pushforward of the marked menu. -/
def seen (c : T) (menu : List (Mark R c)) (q : X → Nat) : Prop :=
  ∃ z, z ∈ menu ∧ counts R rows cell (R.after c z.val z.property) = q

/-- Compute KL on a refined context and its actual prior by the inherited
finite bracket algorithm. Positivity and support come from measured data. -/
def entropyValue (c : T) (z : Mark R c) : RationalKL.BitValue :=
  observedValue (measuredScale R C O J rows F D) alphabet cell cover right c z

include cover right in
/-- No accounting functional or arithmetic calibration is supplied. Each
optimizer row recovers a genuine compatible observed refinement with its
normalized entropy lower cut below every listed competitor's cut. -/
theorem marked_bits_report (c : T) (menu : List (Mark R c)) (q : X → Nat) :
    (∃ z, z ∈ menu ∧ counts R rows cell (R.after c z.val z.property) = q ∧
      ∀ y, y ∈ menu → ∀ m n,
        LogOrder.lowerCut (entropyValue R C O J rows F D alphabet cell cover right c z) m n →
        LogOrder.lowerCut (entropyValue R C O J rows F D alphabet cell cover right c y) m n) ↔
      Optimization.NormalizedOpt alphabet.atoms (counts R rows cell c) (seen R rows cell c menu) q :=
  bits_report (measuredScale R C O J rows F D) alphabet cell cover right c menu q

variable {Y : Type} {K : Accounting.Additive Y} {A : Accounting.Theory K}
variable (L : GradeLaws K A)

include cover right in
/-- The compatible transition readout yields precisely the same constrained
optimizer, in the original marked context and its observed refinements. -/
theorem marked_accounting_report (c : T) (menu : List (Mark R c)) (q : X → Nat) :
    (∃ z, reported (measuredScale R C O J rows F D) cell L c menu z ∧
      counts R rows cell (R.after c z.val z.property) = q) ↔
      Optimization.NormalizedOpt alphabet.atoms (counts R rows cell c) (seen R rows cell c menu) q :=
  composed_report (measuredScale R C O J rows F D) alphabet cell L cover right c menu q

include cover right in
theorem marked_shannon (c : T) (menu : List (Mark R c)) (q : X → Nat)
    (flat : ∀ i, i ∈ alphabet.atoms → alphabet.atoms.length * counts R rows cell c i = rows.depth c+1) :
    (∃ z, reported (measuredScale R C O J rows F D) cell L c menu z ∧
      counts R rows cell (R.after c z.val z.property) = q) ↔
      Optimization.NormalizedMax alphabet.atoms (seen R rows cell c menu) q :=
  composed_shannon (measuredScale R C O J rows F D) alphabet cell L cover right c menu q
    (fun i hi => (flat i hi).trans (atTop R C rows c).symm)

include cover right in
theorem marked_ties (c : T) (menu : List (Mark R c)) {z y : Mark R c} (hz : z ∈ menu) (hy : y ∈ menu)
    (same : ∀ i, counts R rows cell (R.after c z.val z.property) i * (rows.depth (R.after c y.val y.property)+1) =
      counts R rows cell (R.after c y.val y.property) i * (rows.depth (R.after c z.val z.property)+1)) :
    reported (measuredScale R C O J rows F D) cell L c menu z ↔
    reported (measuredScale R C O J rows F D) cell L c menu y := by
  apply same_law_ties (measuredScale R C O J rows F D) alphabet cell L cover right c menu hz hy
  intro i
  change counts R rows cell _ i * rows.index _ G.top = counts R rows cell _ i * rows.index _ G.top
  rw [atTop R C rows, atTop R C rows]
  exact same i

include cover right in
theorem marked_attained (c : T) (z : Mark R c) (rest : List (Mark R c)) :
    ∃ y, reported (measuredScale R C O J rows F D) cell L c (z::rest) y :=
  report_attained (measuredScale R C O J rows F D) alphabet cell L cover right c z rest

end Edition.MarkedAccounting

#print axioms Edition.MarkedAccounting.measuredScale
#print axioms Edition.MarkedAccounting.addition
#print axioms Edition.MarkedAccounting.multiplication
#print axioms Edition.MarkedAccounting.marked_bits_report
#print axioms Edition.MarkedAccounting.marked_accounting_report
#print axioms Edition.MarkedAccounting.marked_shannon
#print axioms Edition.MarkedAccounting.marked_ties
#print axioms Edition.MarkedAccounting.marked_attained
