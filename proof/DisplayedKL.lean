import Edition.FilterNames
import Edition.ObservedDigits
import Edition.MeasuredMenu
import Edition.WeakMeasuredScale

set_option genInjectivity false
namespace Edition.DisplayedKL
open FilterReal RationalKL InteriorKL

def up (b : BitValue) (k : Nat) : Fraction :=
  ⟨b.stream.numerator k, b.divisor*2^k, Nat.mul_pos b.divisor_pos (Nat.pow_pos (by decide))⟩
def low (b : BitValue) (k : Nat) : Fraction :=
  ⟨b.stream.numerator k - 1, b.divisor*2^k, Nat.mul_pos b.divisor_pos (Nat.pow_pos (by decide))⟩

private theorem le_trans {a b c : Fraction} (ab : a.le b) (bc : b.le c) : a.le c :=
  Nat.le_of_not_gt fun bad => Nat.not_lt_of_ge ab (Fraction.le_lt bc (show c.lt a from bad))

private theorem den_succ (d k : Nat) : d*2^(k+1) = d*2^k + d*2^k := by
  change d*(2^k*2) = _
  rw [Nat.mul_succ, Nat.mul_one, Nat.mul_add]

private theorem addMul (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm (x+y) z, Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

private theorem nested_low (b : BitValue) (k : Nat) : (low b k).le (low b (k+1)) := by
  let a := b.stream.numerator k
  let c := b.stream.numerator (k+1)
  have nested : a+a ≤ c+1 := (b.stream.nested k).2
  have span {a c : Nat} (bound : a+a ≤ c+1) : (a-1)+(a-1) ≤ c-1 := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [Nat.succ_add,Nat.add_succ] at bound
      have step := Nat.le_of_succ_le_succ bound
      cases c with
      | zero => exact (Nat.not_succ_le_zero _ step).elim
      | succ m => exact Nat.le_of_succ_le_succ step
  change (a-1)*(b.divisor*2^(k+1)) ≤ (c-1)*(b.divisor*2^k)
  rw [den_succ, Nat.mul_add, ←addMul]
  exact Nat.mul_le_mul_right _ (span nested)

private theorem nested_up (b : BitValue) (k : Nat) : (up b (k+1)).le (up b k) := by
  change b.stream.numerator (k+1) * _ ≤ b.stream.numerator k * (b.divisor*2^(k+1))
  rw [den_succ, Nat.mul_add, ←addMul]
  exact Nat.mul_le_mul_right _ (b.stream.nested k).1

private theorem lower_late (b : BitValue) (k j : Nat) (late : k ≤ j) :
    (low b k).le (up b j) := by
  have go : (low b k).le (low b j) := by
    induction late with
    | refl => exact Nat.le_refl _
    | step _ ih => exact le_trans ih (nested_low b _)
  exact le_trans go (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private theorem upper_late (b : BitValue) (k j : Nat) (late : k ≤ j) :
    (up b j).le (up b k) := by
  induction late with
  | refl => exact Nat.le_refl _
  | step _ ih => exact le_trans (nested_up b _) ih

private theorem adjacent (b : BitValue) (k h : Nat) (small : h ≤ (up b k).den) :
    RealKLExtension.CloseFraction h (up b k).num (up b k).den (low b k).num (low b k).den := by
  let D := b.divisor*2^k
  change ((b.stream.numerator k*D)*h ≤ ((b.stream.numerator k-1)*D)*h+D*D) ∧
    (((b.stream.numerator k-1)*D)*h ≤ (b.stream.numerator k*D)*h+D*D)
  cases b.stream.numerator k with
  | zero => exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | succ n =>
    change ((n+1)*D)*h ≤ (n*D)*h+D*D ∧ (n*D)*h ≤ ((n+1)*D)*h+D*D
    rw [Nat.succ_mul,addMul]
    exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left D small) _,
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

theorem bit_lower_stage (b : BitValue) (a : Fraction) :
    LogOrder.lowerCut b a.num a.den ↔ ∃ k, a.lt (low b k) := by
  have atStage (k : Nat) :
      (a.num*b.divisor)*2^k + a.den < a.den*b.stream.numerator k ↔ a.lt (low b k) := by
    change _ ↔ a.num*(b.divisor*2^k) < (b.stream.numerator k-1)*a.den
    rw [Arithmetic.mul_assoc]
    cases b.stream.numerator k with
    | zero => exact ⟨fun h => (Nat.not_lt_zero _ ((Nat.mul_zero _) ▸ h)).elim,
                       fun h => (Nat.not_lt_zero _ ((Nat.zero_mul _) ▸ h)).elim⟩
    | succ n =>
      rw [Nat.mul_succ, Nat.mul_comm a.den n]
      exact ⟨Nat.lt_of_add_lt_add_right,fun h => Nat.add_lt_add_right h _⟩
  exact ⟨fun ⟨k,h⟩ => ⟨k,(atStage k).mp h⟩,fun ⟨k,h⟩ => ⟨k,(atStage k).mpr h⟩⟩

/-- Every signed rational ray of a real returned with these actual dyadic digits. -/
theorem name_bits_lower (b : BitValue) (v : RealName)
    (digits : ∀ k, FilterNames.digit v k = up b k) (a : Fraction) :
    (FilterNames.nameCut v).lower (.nonnegative a) ↔ LogOrder.lowerCut b a.num a.den := by
  apply (FilterNames.name_lower v a).trans
  apply Iff.trans _ (bit_lower_stage b a).symm
  constructor
  · rintro ⟨r,ar,T,sample⟩
    obtain ⟨m,am,mr⟩ := Fraction.between ar
    let h := m.den*r.den
    let k := T+h
    have bound : h ≤ (up b k).den := Nat.le_trans (Nat.le_add_left h T)
      (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k))) (Nat.le_mul_of_pos_left _ b.divisor_pos))
    have sample' := digits k ▸ sample k (Nat.le_add_right T h)
    exact ⟨k,Fraction.lt_le am (Fraction.margin mr (Nat.le_of_lt sample') (adjacent b k h bound))⟩
  · rintro ⟨k,hit⟩
    obtain ⟨r,ar,rl⟩ := Fraction.between hit
    exact ⟨r,ar,k,fun j hj => (digits j).symm ▸ Fraction.lt_le rl (lower_late b k j hj)⟩

theorem name_bits_upper (b : BitValue) (v : RealName)
    (digits : ∀ k, FilterNames.digit v k = up b k) (a : Fraction) :
    (FilterNames.nameCut v).upper (.nonnegative a) ↔ ∃ k, (up b k).lt a := by
  apply (FilterNames.name_upper v a).trans
  constructor
  · rintro ⟨r,ra,T,late⟩
    exact ⟨T,Fraction.lt_le (digits T ▸ late T (Nat.le_refl _)) (Nat.le_of_lt ra)⟩
  · rintro ⟨k,hit⟩
    obtain ⟨r,ur,ra⟩ := Fraction.between hit
    exact ⟨r,ra,k,fun j hj => (digits j).symm ▸ Fraction.le_lt (upper_late b k j hj) ur⟩

open Probability OperationalReadout ReadoutAccountingComposition
open OperationalJoin (OrderLaws Box)
open Optimization SourceApproximation

universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (J : PresentedJoin.LocalLaws C)
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (nd : A.atoms.Nodup)
variable (cell : X → E) (cover : Partition B cell A.atoms B.top) (c : K) (z : Mark R c)
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))

private theorem center {x : S} {U : S → Prop} (n : Box C x U) : U x := by
  induction n with
  | whole => trivial
  | low _ h => exact h
  | high _ h => exact h
  | meet _ _ p q => exact ⟨p,q⟩

private theorem point_zero (N : Nat) : point G 0 N = G.bottom := by
  cases N with
  | zero => rfl
  | succ k => exact G.first k

theorem positive_count {x : S} {n N : Nat} (eqn : x = point G n N) (pos : C.lt G.bottom x) :
    0 < n := Nat.pos_of_ne_zero (fun h => C.incompatible pos
      (eqn.trans (h ▸ point_zero (G:=G) N) ▸ C.refl G.bottom))

include nd in
/-- The identical displayed pair visits every finite source panel at each
sufficiently fine bit precision. The construction takes no candidate trace. -/
theorem displayed_rays (q p : X → Nat) (hq : 0 < sumMass A.atoms q) (hp : 0 < sumMass A.atoms p)
    (finite : (cost A.atoms q p).finite)
    (rq : ∀ i, i∈A.atoms → R.read (R.after c z.val z.property) (cell i) = point G (q i) (sumMass A.atoms q))
    (rp : ∀ i, i∈A.atoms → R.read c (cell i) = point G (p i) (sumMass A.atoms p)) (t : Fraction) :
    let b := RationalKL.finiteValue A.atoms q p hq hp finite
    let V := MeasuredEntropy.value C O R J A cell cover c z act live
    (V.lower (.nonnegative t) ↔ LogOrder.lowerCut b t.num t.den) ∧
    (V.upper (.nonnegative t) ↔ ∃ k, (up b k).lt t) := by
  let b := RationalKL.finiteValue A.atoms q p hq hp finite
  have bounds := rational_floors A.atoms q p
    (fun i hi => positive_count C (rq i hi) (act i hi)) (fun i hi => positive_count C (rp i hi) (live i hi))
  let pair := rationalPair A.atoms q p hq hp _ (Nat.add_pos_left hq _) bounds.1 bounds.2
  let name := realKL A.atoms nd pair
  have digits (k : Nat) : FilterNames.digit name k = up b k := rfl
  let obs := MeasuredEntropy.observations C O R J A cell cover c z act live
  have sampled : FilterNames.Samples obs (FilterNames.digit name) := by
    intro W
    refine ⟨W.precision,fun k hk => ?_⟩
    let a : HistogramFilter.Sample A.atoms := ⟨q,p,hq,hp,finite,k⟩
    refine ⟨a,⟨?_,?_,hk⟩,rfl⟩
    · exact fun i hi => rq i hi ▸ center C (W.first.neighborhood i hi)
    · exact fun i hi => rp i hi ▸ center C (W.second.neighborhood i hi)
  have same := FilterNames.agree_sampled obs name sampled (.nonnegative t)
  exact ⟨same.1.symm.trans (name_bits_lower b name digits t),same.2.symm.trans (name_bits_upper b name digits t)⟩

variable (P : PresentedJoin.Presentation C) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (OperationalProduct.topology C O))
variable (right : ∀ y i, B.below (B.meet y (cell i)) (cell i))

include C O P F D cover in
/-- The row total and every coordinate belong to the original marked reader. -/
theorem row_recovered (ctx : K) :
    let a := MarkedAccounting.counts R rows cell ctx
    sumMass A.atoms a = rows.depth ctx + 1 ∧
      ∀ i, R.read ctx (cell i) = point G (a i) (sumMass A.atoms a) := by
  let scale := PresentedJoin.countedScale C O P R rows F D
  let a := MarkedAccounting.counts R rows cell ctx
  have valid := row_valid scale A cell cover ctx
  have total : sumMass A.atoms a = rows.depth ctx + 1 :=
    (AccountingCode.sum_agrees _ _).trans (valid.2.trans (MarkedAccounting.atTop R C rows ctx))
  refine ⟨total,?_⟩
  intro i
  rw [total]
  exact (rows.represents ctx _ (Or.inr ⟨cell i,rfl⟩)).2

include nd in
/-- Exact signed positive/negative tests on the bit observation computed from
the initially displayed integer row and the actual reached integer row. -/
theorem marked_interior_rays (t : Fraction) :
    let b := observedValue (PresentedJoin.countedScale C O P R rows F D) A cell cover right c z
    let V := MeasuredEntropy.value C O R P.toLocalLaws A cell cover c z act live
    (V.lower (.nonnegative t) ↔ LogOrder.lowerCut b t.num t.den) ∧
    (V.upper (.nonnegative t) ↔ ∃ k, (up b k).lt t) := by
  let a := MarkedAccounting.counts R rows cell
  let u := R.after c z.val z.property
  have eqn := row_recovered C O R A cell cover P rows F D
  have hq : 0 < sumMass A.atoms (a u) := (eqn u).1.symm ▸ Nat.zero_lt_succ _
  have hp : 0 < sumMass A.atoms (a c) := (eqn c).1.symm ▸ Nat.zero_lt_succ _
  have fin := (cost_finite_iff A.atoms (a u) (a c) hq).mpr (fun i hi _ =>
    positive_count C ((eqn c).2 i) (live i hi))
  exact displayed_rays C O R P.toLocalLaws A nd cell cover c z act live (a u) (a c) hq hp fin
    (fun i _ => (eqn u).2 i) (fun i _ => (eqn c).2 i) t

/-- A bottom reached cell excludes the strict-interior gate. -/
theorem zero_excludes_active {ctx : K} {i : X} (hi : i∈A.atoms) (zero : R.read ctx (cell i) = G.bottom) :
    ¬ (∀ j, j∈A.atoms → C.lt G.bottom (R.read ctx (cell j))) :=
  by
  intro h
  have crossed := h i hi
  rw [zero] at crossed
  exact C.incompatible crossed (C.refl _)

variable (menu : List (MeasuredMenu.Candidate C R A cell c))

include nd in
theorem candidate_order (z y : MeasuredMenu.Candidate C R A cell c) :
    let b := observedValue (PresentedJoin.countedScale C O P R rows F D) A cell cover right c
    let V := MeasuredMenu.actual C O R P.toLocalLaws A cell cover c live
    MeasuredMenu.LE (V z) (V y) ↔ ∀ m n, LogOrder.lowerCut (b z.val) m n → LogOrder.lowerCut (b y.val) m n := by
  let b := observedValue (PresentedJoin.countedScale C O P R rows F D) A cell cover right c
  have side (k : MeasuredMenu.Candidate C R A cell c) (t : Fraction) :=
    (marked_interior_rays C O R A nd cell cover c k.val k.property live P rows F D right t).1
  constructor
  · intro le m n hit
    cases n with
    | zero =>
      obtain ⟨k,h⟩ := hit
      exact (Nat.not_lt_zero _ ((Nat.zero_mul _) ▸ h)).elim
    | succ n =>
      let t : Fraction := ⟨m,n+1,Nat.zero_lt_succ n⟩
      exact (side y t).mp (le (.nonnegative t) ((side z t).mpr hit))
  · intro le t ht
    cases t with
    | negative => exact True.intro
    | nonnegative t => exact (side y t).mpr (le t.num t.den ((side z t).mp ht))

private theorem mapped {T : Type u} {U : Type v} (f : T → U) (xs : List T) (y : U) :
    y ∈ xs.map f ↔ ∃ x, x∈xs ∧ f x=y := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons x xs ih =>
    constructor
    · intro hy
      cases hy with
      | head => exact ⟨x,.head _,rfl⟩
      | tail _ hit =>
        obtain ⟨w,hw,eq⟩ := ih.mp hit
        exact ⟨w,.tail _ hw,eq⟩
    · rintro ⟨w,hw,eq⟩
      cases hw with
      | head => exact eq ▸ List.Mem.head _
      | tail _ h => exact .tail _ (ih.mpr ⟨_,h,eq⟩)

include nd F D right in
/-- The image of all actual cut minimizers is exactly the finite normalized
optimizer on the original reached rows, including ties. -/
theorem strict_interior_optimizer (q : X → Nat) :
    (∃ z, MeasuredMenu.IsMin (MeasuredMenu.actual C O R P.toLocalLaws A cell cover c live) menu z ∧
      MarkedAccounting.counts R rows cell (R.after c z.val.val z.val.property) = q) ↔
    NormalizedOpt A.atoms (MarkedAccounting.counts R rows cell c)
      (MarkedAccounting.seen R rows cell c (menu.map Subtype.val)) q := by
  let scale := PresentedJoin.countedScale C O P R rows F D
  have image := bits_report scale A cell cover right c (menu.map Subtype.val) q
  apply Iff.trans _ image
  have ord := candidate_order C O R A nd cell cover c live P rows F D right
  constructor
  · rintro ⟨z,⟨zin,best⟩,eq⟩
    refine ⟨z.val,(mapped _ _ _).mpr ⟨z,zin,rfl⟩,eq,?_⟩
    intro y hy
    obtain ⟨w,mem,e⟩ := (mapped _ _ _).mp hy
    exact e ▸ (ord z w).mp (best w mem)
  · rintro ⟨z,zin,eq,best⟩
    obtain ⟨a,ain,ae⟩ := (mapped _ _ _).mp zin
    cases ae
    refine ⟨a,⟨ain,?_⟩,eq⟩
    exact fun w hw => (ord a w).mpr (best w.val ((mapped _ _ _).mpr ⟨w,hw,rfl⟩))

omit [DecidableEq X] in
include O P F D in
/-- Conditioning on a marked event gives a zero count and a bottom reading
in every cell whose prior intersection with the event reads bottom. -/
theorem null_intersection_cell (i : X) (null : R.read c (B.meet z.val (cell i)) = G.bottom) :
    let ctx := R.after c z.val z.property
    MarkedAccounting.counts R rows cell ctx i = 0 ∧ R.read ctx (cell i) = G.bottom := by
  let scale := PresentedJoin.countedScale C O P R rows F D
  have joint := posterior_joint scale cell c z i
  rw [null,scale.null,Nat.zero_mul] at joint
  have mark := scale.live c z.val z.property
  let ctx := R.after c z.val z.property
  have count : MarkedAccounting.counts R rows cell ctx i = 0 :=
    Nat.eq_zero_of_not_pos (fun positive => Nat.not_lt_zero _ (joint.symm ▸ Nat.mul_pos mark positive))
  have observed := (rows.represents ctx _ (Or.inr ⟨cell i,rfl⟩)).2
  change R.read ctx (cell i) = G.mark (rows.depth ctx) (MarkedAccounting.counts R rows cell ctx i) at observed
  rw [count,G.first] at observed
  exact ⟨count,observed⟩

include O P rows F D in
/-- The two empty-event identities hold on full signal tables. An atom
in any excluded signal fibre cannot satisfy the post-mark positivity gate. -/
theorem hard_signal_excludes_full_table
    (empty_disjoint : B.disjoint B.bottom B.bottom) (empty_union : B.union B.bottom B.bottom = B.bottom)
    {i : X} (listed : i ∈ A.atoms) (other_signal : B.meet z.val (cell i) = B.bottom) :
    ¬ (∀ j, j∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell j))) := by
  let scale := PresentedJoin.countedScale C O P R rows F D
  have two := scale.add c _ _ (R.disjointRead c _ _ empty_disjoint)
  rw [empty_union] at two
  have emptyCount : scale.units c (R.read c B.bottom) = 0 := Nat.eq_zero_of_not_pos (fun pos => Nat.ne_of_lt (Nat.lt_add_of_pos_right pos) two)
  have e := (rows.represents c _ (Or.inr ⟨B.bottom,rfl⟩)).2
  change rows.index c (R.read c B.bottom) = 0 at emptyCount
  rw [emptyCount,G.first] at e
  have joint : R.read c (B.meet z.val (cell i)) = G.bottom := (congrArg (R.read c) other_signal).trans e
  exact zero_excludes_active C R A cell listed (null_intersection_cell C O R cell c z P rows F D i joint).2

end Edition.DisplayedKL
#print axioms Edition.DisplayedKL.name_bits_lower
#print axioms Edition.DisplayedKL.name_bits_upper
#print axioms Edition.DisplayedKL.positive_count
#print axioms Edition.DisplayedKL.displayed_rays
#print axioms Edition.DisplayedKL.row_recovered
#print axioms Edition.DisplayedKL.marked_interior_rays
#print axioms Edition.DisplayedKL.zero_excludes_active
#print axioms Edition.DisplayedKL.candidate_order
#print axioms Edition.DisplayedKL.strict_interior_optimizer
#print axioms Edition.DisplayedKL.null_intersection_cell
#print axioms Edition.DisplayedKL.hard_signal_excludes_full_table
