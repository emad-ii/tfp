import Edition.PartitionApproximation
import Edition.SourceApproximation
import Edition.InteriorKL
set_option genInjectivity false
namespace Edition.HistogramFilter
open Probability OperationalProduct
open OperationalJoin (OrderLaws Box)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition)
open SourceApproximation RealKLExtension Optimization
universe u v w
variable {S : Type u} {G : Grid S} {X : Type} [DecidableEq X]
variable (C : MarkedOrder G) (O : OrderLaws C) (xs : List X) (x : X → S)

structure Region where
  test : X → S → Prop
  neighborhood : ∀ i, i ∈ xs → Box C (x i) (test i)

def Region.inter {x : X → S} (r s : Region C xs x) : Region C xs x where
  test i y := r.test i y ∧ s.test i y
  neighborhood i h := .meet (r.neighborhood i h) (s.neighborhood i h)

def inside {x : X → S} (r : Region C xs x) (q : X → Nat) : Prop :=
  ∀ i, i ∈ xs → r.test i (point G (q i) (sumMass xs q))

private theorem chooseFinite {Y : Type v} (xs : List X) (pred : X → Y → Prop)
    (fallback : Y) (per : ∀ i, i∈xs → ∃ y, pred i y) :
    ∃ f : X → Y, ∀ i, i∈xs → pred i (f i) := by
  induction xs with
  | nil => exact ⟨fun _ => fallback,fun _ h => nomatch h⟩
  | cons i xs ih =>
    obtain ⟨y,head⟩ := per i (.head _)
    obtain ⟨f,tail⟩ := ih (fun j hj => per j (.tail _ hj))
    refine ⟨fun j => if j=i then y else f j,?_⟩
    intro j hj
    by_cases eq : j=i
    · cases eq
      change pred i (if i=i then y else f i)
      rw [ite_eq_left rfl]
      exact head
    · change pred j (if j=i then y else f j)
      rw [ite_eq_right eq]
      cases hj with
      | head => exact (eq rfl).elim
      | tail _ h => exact tail _ h

include O in
theorem close_region (h : Nat) :
    ∃ r : Region C xs x, ∀ q p, 0<sumMass xs q → 0<sumMass xs p →
      inside C xs r q → inside C xs r p → InteriorKL.Near xs h q p := by
  let test (i : X) (U : S → Prop) := Box C (x i) U ∧ ∀ {a A b B : Nat}, 0<A → 0<B → a≤A → b≤B →
    U (point G a A) → U (point G b B) → CloseFraction h a A b B
  obtain ⟨u,atU⟩ := chooseFinite xs test (fun _ => True) (fun i _ => small_box C O (x i) h)
  exact ⟨⟨u,fun i hi => (atU i hi).1⟩,fun q p qpos ppos aq bp i hi =>
    (atU i hi).2 qpos ppos (count_le q hi) (count_le p hi) (aq i hi) (bp i hi)⟩

theorem floor_region (positive : ∀ i, i∈xs → C.lt G.bottom (x i)) :
    ∃ F : Nat, 0<F ∧ ∃ r : Region C xs x, ∀ q, 0<sumMass xs q → inside C xs r q → InteriorKL.Floors xs F q := by
  let test (i : X) (p : Nat × (S → Prop)) := Box C (x i) p.2 ∧
    ∀ {a A : Nat}, 0<A → a≤A → p.2 (point G a A) → A ≤ p.1*a
  have per (i : X) (hi : i∈xs) : ∃ p, test i p := by
    obtain ⟨d,U,h,ok⟩ := floor_box C (positive i hi)
    exact ⟨(d,U),h,ok⟩
  obtain ⟨u,atU⟩ := chooseFinite xs test (0,fun _ => True) per
  let F := sumMass xs (fun i => (u i).1)
  refine ⟨F+1,Nat.zero_lt_succ _,⟨fun i => (u i).2,fun i hi => (atU i hi).1⟩,?_⟩
  intro q hq hr i hi
  exact Nat.le_trans ((atU i hi).2 hq (count_le q hi) (hr i hi))
    (Nat.mul_le_mul_right _ (Nat.le_trans (count_le (fun z => (u z).1) hi) (Nat.le_succ F)))

variable {E : Type v} {T : Type w} {B : Events E} {op : S → S → S}
variable (R : Raw (K:=T) B G.bottom G.top G.join op) (J : PresentedJoin.LocalLaws C)
variable (A : Accounting.Alphabet X) (cell : X → E) (cover : Partition B cell A.atoms B.top)

include O J cover in
theorem inhabited_row (c : T) (r : Region C A.atoms (fun i => R.read c (cell i))) :
    ∃ q, 0<sumMass A.atoms q ∧ inside C A.atoms r q := by
  obtain ⟨d,p,valid,eq,ok⟩ := PartitionApproximation.observed_histogram C O J R c A cover r.test r.neighborhood
  have total := (AccountingCode.sum_agrees A.atoms p.num).trans (valid.2.trans eq)
  exact ⟨p.num,total.symm ▸ Nat.zero_lt_succ _,fun i hi => total.symm ▸ (ok i hi).2⟩

structure Sample (xs : List X) where
  q : X → Nat
  p : X → Nat
  qpos : 0 < sumMass xs q
  ppos : 0 < sumMass xs p
  finite : (cost xs q p).finite
  digit : Nat

def bits (a : Sample xs) := InteriorKL.bits xs a.q a.p a.qpos a.ppos a.finite
def num (a : Sample xs) := InteriorKL.upperNum (bits xs a) a.digit
def den (a : Sample xs) := InteriorKL.upperDen (bits xs a) a.digit
omit [DecidableEq X] in
theorem den_pos (a : Sample xs) : 0 < den xs a :=
  Nat.mul_pos (bits xs a).divisor_pos (Nat.pow_pos (by decide : 0<2))

structure Panel (x y : X → S) where
  first : Region C xs x
  second : Region C xs y
  precision : Nat

def accepts {x y : X → S} (r : Panel C xs x y) (a : Sample xs) : Prop :=
  inside C xs r.first a.q ∧ inside C xs r.second a.p ∧ r.precision ≤ a.digit

def meet {x y : X → S} (a b : Panel C xs x y) : Panel C xs x y :=
  ⟨a.first.inter C xs b.first,a.second.inter C xs b.second,a.precision+b.precision⟩

omit [DecidableEq X] in
theorem meet_le {x y : X → S} (a b : Panel C xs x y) (v : Sample xs) (ok : accepts C xs (meet C xs a b) v) :
    accepts C xs a v ∧ accepts C xs b v :=
  ⟨⟨fun i hi => (ok.1 i hi).1,fun i hi => (ok.2.1 i hi).1,Nat.le_trans (Nat.le_add_right _ _) ok.2.2⟩,
   ⟨fun i hi => (ok.1 i hi).2,fun i hi => (ok.2.1 i hi).2,Nat.le_trans (Nat.le_add_left _ _) ok.2.2⟩⟩

include O J cover in
theorem inhabited_panel (c t : T)
    (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))
    (w : Panel C A.atoms (fun i => R.read t (cell i)) (fun i => R.read c (cell i))) :
    ∃ v, accepts C A.atoms w v := by
  obtain ⟨F,_,r,floor⟩ := floor_region C A.atoms _ live
  obtain ⟨q,hq,iq⟩ := inhabited_row C O R J A cell cover t w.first
  obtain ⟨p,hp,ip⟩ := inhabited_row C O R J A cell cover c (w.second.inter C A.atoms r)
  exact ⟨⟨q,p,hq,hp,InteriorKL.reference_floor_finite _ _ _ hq hp F (floor p hp (fun i hi => (ip i hi).2)),w.precision⟩,
    iq,fun i hi => (ip i hi).1,Nat.le_refl _⟩

include O in
theorem small_panel {x y : X → S} (act : ∀ i, i∈xs → C.lt G.bottom (x i))
    (live : ∀ i, i∈xs → C.lt G.bottom (y i)) (h : Nat) :
    ∃ w : Panel C xs x y, ∀ a b, accepts C xs w a → accepts C xs w b →
      CloseFraction h (num xs a) (den xs a) (num xs b) (den xs b) := by
  obtain ⟨f,positive,p,pf⟩ := floor_region C xs x act
  obtain ⟨g,_,s,sf⟩ := floor_region C xs y live
  let F := f+g
  let j := InteriorKL.mesh (2*(3*(h+1))) F xs.length
  obtain ⟨q,nearQ⟩ := close_region C O xs x j
  obtain ⟨r,nearP⟩ := close_region C O xs y j
  refine ⟨⟨p.inter C xs q,s.inter C xs r,h*2⟩,?_⟩
  intro a b da db
  have floorQ (v : Sample xs) (iv : inside C xs (p.inter C xs q) v.q) : InteriorKL.Floors xs F v.q :=
    fun i hi => Nat.le_trans (pf v.q v.qpos (fun k hk => (iv k hk).1) i hi)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have floorP (v : Sample xs) (iv : inside C xs (s.inter C xs r) v.p) : InteriorKL.Floors xs F v.p :=
    fun i hi => Nat.le_trans (sf v.p v.ppos (fun k hk => (iv k hk).1) i hi)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  exact InteriorKL.observed_digit_bound xs a.q a.p b.q b.p a.qpos a.ppos b.qpos b.ppos a.finite b.finite
    a.digit b.digit h F (Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)) da.2.2 db.2.2
    (floorQ a da.1) (floorP a da.2.1) (floorQ b db.1) (floorP b db.2.1)
    (nearQ a.q b.q a.qpos b.qpos (fun k hk => (da.1 k hk).2) (fun k hk => (db.1 k hk).2))
    (nearP a.p b.p a.ppos b.ppos (fun k hk => (da.2.1 k hk).2) (fun k hk => (db.2.1 k hk).2))

end Edition.HistogramFilter
#print axioms Edition.HistogramFilter.inhabited_panel
#print axioms Edition.HistogramFilter.small_panel
