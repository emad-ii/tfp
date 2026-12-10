import Edition.IntervalRealization
import Edition.PresentedJoin
import Edition.ContinuousSum
import Edition.ReadoutAccountingComposition
import Edition.Optimization
set_option genInjectivity false

namespace Edition.PartitionApproximation
open Probability OperationalJoin
open Optimization (sumMass)
universe u v w
variable {S : Type u} {G : Grid S}

private theorem row (d e : Nat) : (d*(e+1)+e)+1 = (d+1)*(e+1) := by
  rw [Nat.succ_mul,Nat.add_assoc]

private theorem scale (C : MarkedOrder G) (d i e k : Nat) (hi : i ≤ d+1) (len : e+1=(d+1)*k) :
    G.mark d i = G.mark e (i*k) := by
  have hh : i*k ≤ e+1 := len.symm ▸ Nat.mul_le_mul_right k hi
  have cross : i*(e+1) = (i*k)*(d+1) := by rw [len,Arithmetic.mul_assoc,Nat.mul_comm k]
  exact C.antisymm ((C.markedOrder _ _ _ _ hi hh).mpr (Nat.le_of_eq cross))
    ((C.markedOrder _ _ _ _ hh hi).mpr (Nat.le_of_eq cross.symm))

private theorem sameRow (C : MarkedOrder G) {d i j : Nat} (hi : i ≤ d+1) (hj : j ≤ d+1) :
    C.le (G.mark d i) (G.mark d j) ↔ i ≤ j :=
  ⟨fun h => Nat.le_of_mul_le_mul_right ((C.markedOrder _ _ _ _ hi hj).mp h) (Nat.zero_lt_succ _),
   fun h => (C.markedOrder _ _ _ _ hi hj).mpr (Nat.mul_le_mul_right _ h)⟩

/-- The full rational interval from l to h lies in the requested box. -/
def Bound (C : MarkedOrder G) (x : S) (U : S → Prop) (d l h : Nat) :=
  l ≤ d+1 ∧ h ≤ d+1 ∧ C.le (G.mark d l) x ∧ C.le x (G.mark d h) ∧
    ∀ a, C.le (G.mark d l) a → C.le a (G.mark d h) → U a

private theorem refineBound {C : MarkedOrder G} {x : S} {U : S → Prop} {d l h : Nat}
    (b : Bound C x U d l h) (e k : Nat) (len : e+1=(d+1)*k) : Bound C x U e (l*k) (h*k) := by
  obtain ⟨hl,hh,lx,xh,inside⟩ := b
  have el := scale C d l e k hl len
  have eh := scale C d h e k hh len
  exact ⟨len.symm ▸ Nat.mul_le_mul_right k hl,len.symm ▸ Nat.mul_le_mul_right k hh,
    el ▸ lx,eh ▸ xh,fun _ la ah => inside _ (el.symm ▸ la) (eh.symm ▸ ah)⟩

theorem boxBound (C : MarkedOrder G) (O : OrderLaws C) {x U} (box : Box C x U) :
    ∃ d l h, Bound C x U d l h := by
  induction box with
  | whole =>
    exact ⟨0,0,1,Nat.zero_le _,Nat.le_refl _,(G.first 0).symm ▸ C.bottom_le _,
      (G.last 0).symm ▸ pointBelowTop C _,fun _ _ _ => True.intro⟩
  | low a ax =>
    obtain ⟨d,l,hl,al,lx⟩ := C.between ax
    exact ⟨d,l,d+1,hl,Nat.le_refl _,C.weak lx,(G.last d).symm ▸ pointBelowTop C _,
      fun _ ly _ => O.lt_le al ly⟩
  | high a xa =>
    obtain ⟨d,h,hh,xh,ha⟩ := C.between xa
    exact ⟨d,0,h,Nat.zero_le _,hh,(G.first d).symm ▸ C.bottom_le _,C.weak xh,
      fun _ _ yh => O.le_lt yh ha⟩
  | meet _ _ ih1 ih2 =>
    obtain ⟨d,l,h,first⟩ := ih1
    obtain ⟨e,r,s,second⟩ := ih2
    let D := d*(e+1)+e
    have hd := row d e
    have he := hd.trans (Nat.mul_comm _ _)
    obtain ⟨lh,hh,lx,xh,one⟩ := refineBound first D (e+1) hd
    obtain ⟨rh,sh,rx,xs,two⟩ := refineBound second D (d+1) he
    let L := l*(e+1); let H := h*(e+1); let R := r*(d+1); let T := s*(d+1)
    have lower : ∃ a, a ≤ D+1 ∧ C.le (G.mark D a) x ∧ C.le (G.mark D L) (G.mark D a) ∧
        C.le (G.mark D R) (G.mark D a) := by
      cases Nat.le_total L R with
      | inl p => exact ⟨R,rh,rx,(sameRow C lh rh).mpr p,C.refl _⟩
      | inr p => exact ⟨L,lh,lx,C.refl _,(sameRow C rh lh).mpr p⟩
    obtain ⟨a,ah,ax,la,ra⟩ := lower
    have upper : ∃ b, b ≤ D+1 ∧ C.le x (G.mark D b) ∧ C.le (G.mark D b) (G.mark D H) ∧
        C.le (G.mark D b) (G.mark D T) := by
      cases Nat.le_total H T with
      | inl p => exact ⟨H,hh,xh,C.refl _,(sameRow C hh sh).mpr p⟩
      | inr p => exact ⟨T,sh,xs,(sameRow C sh hh).mpr p,C.refl _⟩
    obtain ⟨b,bh,xb,bh',bt⟩ := upper
    exact ⟨D,a,b,ah,bh,ax,xb,fun _ ay yb => ⟨one _ (C.trans la ay) (C.trans yb bh'),
      two _ (C.trans ra ay) (C.trans yb bt)⟩⟩

variable {X : Type} [DecidableEq X]

/-- A single row brackets any finite collection of prescribed order
neighborhoods. Duplicate labels impose the identical predicate. -/
theorem commonBoundsOf (C : MarkedOrder G)
    (xs : List X) (x : X → S) (U : X → S → Prop) (bounds : ∀ i, i ∈ xs → ∃ d l h, Bound C (x i) (U i) d l h) :
    ∃ d, ∃ l h : X → Nat, ∀ i, i ∈ xs → Bound C (x i) (U i) d (l i) (h i) := by
  induction xs with
  | nil => exact ⟨0,fun _ => 0,fun _ => 0,fun _ mem => nomatch mem⟩
  | cons a tail ih =>
    obtain ⟨d,l,h,head⟩ := bounds a (.head _)
    obtain ⟨e,r,s,rest⟩ := ih (fun i mem => bounds i (.tail _ mem))
    let D := d*(e+1)+e
    refine ⟨D,fun i => if i=a then l*(e+1) else r i*(d+1),
      fun i => if i=a then h*(e+1) else s i*(d+1),?_⟩
    intro i mem
    change Bound C (x i) (U i) D (if i=a then _ else _) (if i=a then _ else _)
    by_cases eqv : i=a
    · cases eqv; rw [ite_eq_left (Eq.refl a),ite_eq_left (Eq.refl a)]
      exact refineBound head D (e+1) (row d e)
    · rw [ite_eq_right eqv,ite_eq_right eqv]
      cases mem with
      | head => exact False.elim (eqv rfl)
      | tail _ mt => exact refineBound (rest i mt) D (d+1) ((row d e).trans (Nat.mul_comm _ _))

theorem commonBounds (C : MarkedOrder G) (O : OrderLaws C)
    (xs : List X) (x : X → S) (U : X → S → Prop) (boxes : ∀ i, i ∈ xs → Box C (x i) (U i)) :
    ∃ d, ∃ l h : X → Nat, ∀ i, i ∈ xs → Bound C (x i) (U i) d (l i) (h i) :=
  commonBoundsOf C xs x U (fun i mem => boxBound C O (boxes i mem))

private theorem cancelRight {a b k : Nat} (h : a+k ≤ b+k) : a≤b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
private theorem cancelLeft {a b k : Nat} (h : k+a ≤ k+b) : a≤b := by
  rw [Nat.add_comm k a,Nat.add_comm k b] at h
  exact cancelRight h

private theorem gap {a b : Nat} (h : a≤b) : ∃ c, a+c=b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step h ih => obtain ⟨c,e⟩ := ih; exact ⟨c+1,congrArg Nat.succ e⟩

private theorem cancelSub (a k : Nat) : (a+k)-k=a := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Nat.succ_sub_succ _ _).trans ih

private def take (n h L : Nat) := if n≤h+L then n-L else h

private theorem splitRange {a A b B n : Nat} (ab : a≤b) (AB : A≤B)
    (lo : a+A≤n) (hi : n≤b+B) :
    let c := take n b A
    a≤c ∧ c≤b ∧ A≤n-c ∧ n-c≤B ∧ c+(n-c)=n := by
  by_cases left : n≤b+A
  · obtain ⟨c,hc⟩ := gap (Nat.le_trans (Nat.le_add_left A a) lo)
    have eqv := (Nat.add_comm c A).trans hc
    have eqc : take n b A = c := (ite_eq_left left).trans ((congrArg (·-A) eqv.symm).trans (cancelSub c A))
    change a ≤ take n b A ∧ _
    rw [eqc]
    have er := (congrArg (·-c) hc.symm).trans (cancelSub A c)
    rw [er]
    exact ⟨cancelRight (eqv.symm ▸ lo),cancelRight (eqv.symm ▸ left),Nat.le_refl _,AB,eqv⟩
  · have full := Nat.le_of_lt (Nat.lt_of_not_ge left)
    obtain ⟨C,e⟩ := gap (Nat.le_trans (Nat.le_add_right b A) full)
    have eqc : take n b A = b := ite_eq_right left
    change a ≤ take n b A ∧ _
    rw [eqc]
    have er := (congrArg (·-b) (e.symm.trans (Nat.add_comm b C))).trans (cancelSub C b)
    rw [er]
    exact ⟨ab,Nat.le_refl _,cancelLeft (e.symm ▸ full),cancelLeft (e.symm ▸ hi),e⟩

omit [DecidableEq X] in
private theorem massOrder (xs : List X) (l h : X → Nat) (ok : ∀ i, i∈xs → l i≤h i) :
    sumMass xs l ≤ sumMass xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (ok a (.head _)) (ih (fun i m => ok i (.tail _ m)))

omit [DecidableEq X] in
private theorem massCongr (xs : List X) (p q : X → Nat) (h : ∀ i, i∈xs → p i=q i) :
    sumMass xs p = sumMass xs q := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (congrArg (·+sumMass xs p) (h a (.head _))).trans (congrArg (q a+·) (ih (fun i m => h i (.tail _ m))))

private theorem indicatorPos {xs : List X} {i : X} (h : i∈xs) :
    1 ≤ Accounting.sumN xs (Accounting.indicator i) := by
  induction h with
  | head =>
    change 1 ≤ (if _ = _ then 1 else 0) + _
    rw [ite_eq_left (Eq.refl _)]
    exact Nat.le_add_right _ _
  | tail a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Each alphabet label occurs at most once in this enumeration. -/
def Once (xs : List X) := ∀ i, Accounting.sumN xs (Accounting.indicator i) ≤ 1

/-- Deterministic integer allocation. Each cell takes the largest count
allowed by its own upper bound and the remaining lower requirements. -/
def counts (xs : List X) (l h : X → Nat) (n : Nat) (i : X) : Nat :=
  match xs with
  | [] => 0
  | a::tail =>
    let head := take n (h a) (sumMass tail l)
    if i=a then head else counts tail l h (n-head) i

/-- Every feasible range total is attained by these computed counts. -/
theorem allocate (xs : List X) (once : Once xs) (l h : X → Nat)
    (ok : ∀ i, i∈xs → l i≤h i) (n : Nat) (lo : sumMass xs l ≤ n) (hi : n ≤ sumMass xs h) :
    sumMass xs (counts xs l h n) = n ∧ ∀ i, i∈xs → l i ≤ counts xs l h n i ∧ counts xs l h n i ≤ h i := by
  induction xs generalizing n with
  | nil => exact ⟨Nat.le_antisymm (Nat.zero_le _) hi,fun _ mem => nomatch mem⟩
  | cons a xs ih =>
    have once' : Once xs := fun i => Nat.le_trans (Nat.le_add_left _ _) (once i)
    have unique : a ∉ xs := by
      intro mem
      have over := Nat.add_le_add_left (indicatorPos mem) 1
      have small := once a
      change (if a=a then 1 else 0) + Accounting.sumN xs (Accounting.indicator a) ≤ 1 at small
      rw [ite_eq_left (Eq.refl a)] at small
      exact Nat.not_succ_le_self 1 (Nat.le_trans over small)
    have order := fun i m => ok i (.tail a m)
    let c := take n (h a) (sumMass xs l)
    obtain ⟨lc,ch,lC,Ch,cn⟩ := splitRange (ok a (.head _)) (massOrder xs l h order) lo hi
    obtain ⟨sum,inside⟩ := ih once' order (n-c) lC Ch
    let q := counts (a::xs) l h n
    have eqA : q a = c := ite_eq_left rfl
    have eqT (i : X) (mem : i∈xs) : q i = counts xs l h (n-c) i :=
      ite_eq_right (fun (eqv : i=a) => unique (eqv ▸ mem))
    constructor
    · change q a + sumMass xs q = n
      rw [eqA,massCongr xs q _ eqT,sum,cn]
    · intro i mem
      change l i ≤ q i ∧ q i ≤ h i
      cases mem with
      | head => exact eqA.symm ▸ ⟨lc,ch⟩
      | tail _ h => exact (eqT i h).symm ▸ inside i h

variable {E : Type v} {K : Type w} {B : OperationalReadout.Events E}
  {op : S → S → S} {cell : X → E}

omit [DecidableEq X] in
/-- The measured sum at every node lies above the sum of any chosen lower
cell ticks, and below any in-range sum of matching upper cell ticks. -/
theorem partition_bounds (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op) (c : K)
    {xs : List X} {event : E} (tree : ReadoutAccountingComposition.Partition B cell xs event)
    (d : Nat) (l h : X → Nat)
    (cellBound : ∀ i, i∈xs → l i ≤ d+1 ∧ h i ≤ d+1 ∧
      C.le (G.mark d (l i)) (R.read c (cell i)) ∧ C.le (R.read c (cell i)) (G.mark d (h i))) :
    sumMass xs l ≤ d+1 ∧ C.le (G.mark d (sumMass xs l)) (R.read c event) ∧
      (sumMass xs h ≤ d+1 → C.le (R.read c event) (G.mark d (sumMass xs h))) := by
  induction tree with
  | one i =>
    obtain ⟨hl,_,lo,hi⟩ := cellBound i (.head _)
    exact ⟨hl,lo,fun _ => hi⟩
  | @cons xs a i tail dis ih =>
    obtain ⟨hl,hh,ilo,ihi⟩ := cellBound i (.head _)
    obtain ⟨total,lower,upper⟩ := ih (fun j mem => cellBound j (.tail _ mem))
    have rep := PresentedJoin.graph_sum C O J (R.disjointRead c _ _ dis)
    have first : (sourceCut C (R.read c (cell i))).mem d (l i) := ⟨hl,ilo⟩
    have rest : (sourceCut C (R.read c a)).mem d (sumMass xs l) := ⟨total,lower⟩
    exact ⟨rep.1 d _ _ first rest,ContinuousSum.lower C rep d _ _ first rest,
      fun cap => ContinuousSum.upper C rep d _ _ hh
        (Nat.le_trans (Nat.le_add_left _ _) cap) cap ihi (upper (Nat.le_trans (Nat.le_add_left _ _) cap))⟩

omit [DecidableEq X] in
private theorem sumAsMass (xs : List X) (q : X → Nat) : Accounting.sumN xs q = sumMass xs q := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (q a + ·) ih

/-- Every finite family of prescribed order neighborhoods on the readings
of a genuine partition is hit by one normalized rational histogram. -/
theorem histogram_of_bounds (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op) (c : K) (F : Accounting.Alphabet X)
    (cover : ReadoutAccountingComposition.Partition B cell F.atoms B.top)
    (U : X → S → Prop) (bounds : ∀ i, i∈F.atoms → ∃ d l h, Bound C (R.read c (cell i)) (U i) d l h) :
    ∃ d, ∃ p : Accounting.Hist X, Accounting.Valid F p ∧ p.den=d+1 ∧
      ∀ i, i∈F.atoms → p.num i ≤ d+1 ∧ U i (G.mark d (p.num i)) := by
  obtain ⟨d,l,h,common⟩ := commonBoundsOf C F.atoms _ U bounds
  have bounds := partition_bounds C O J R c cover d l h (fun i mem =>
    let t := common i mem
    ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩)
  have total : d+1 ≤ sumMass F.atoms h := by
    apply Nat.le_of_not_gt
    intro bad
    have cap := Nat.le_of_lt bad
    have weak := bounds.2.2 cap
    rw [R.topRead,G.last d |>.symm] at weak
    exact Nat.not_le_of_gt bad ((sameRow C (Nat.le_refl _) cap).mp weak)
  let q := counts F.atoms l h (d+1)
  obtain ⟨eqv,inside⟩ := allocate F.atoms (fun i => Nat.le_of_eq (F.once i)) l h (fun i mem =>
    let t := common i mem
    (sameRow C t.1 t.2.1).mp (C.trans t.2.2.1 t.2.2.2.1)) (d+1) bounds.1 total
  refine ⟨d,⟨d+1,q⟩,⟨Nat.zero_lt_succ _,(sumAsMass _ _).trans eqv⟩,rfl,?_⟩
  intro i mem
  obtain ⟨hl,hh,lx,xh,inbox⟩ := common i mem
  obtain ⟨lo,hi⟩ := inside i mem
  have ok := Nat.le_trans hi hh
  exact ⟨ok,inbox _ ((sameRow C hl ok).mpr lo) ((sameRow C ok hh).mpr hi)⟩

/-- Every finite family of prescribed order neighborhoods on the readings
of a genuine partition is hit by one normalized rational histogram. -/
theorem observed_histogram (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op) (c : K) (F : Accounting.Alphabet X)
    (cover : ReadoutAccountingComposition.Partition B cell F.atoms B.top)
    (U : X → S → Prop) (boxes : ∀ i, i∈F.atoms → Box C (R.read c (cell i)) (U i)) :
    ∃ d, ∃ p : Accounting.Hist X, Accounting.Valid F p ∧ p.den=d+1 ∧
      ∀ i, i∈F.atoms → p.num i ≤ d+1 ∧ U i (G.mark d (p.num i)) := histogram_of_bounds C O J R c F cover U (fun i mem => boxBound C O (boxes i mem))

private theorem gapRow (C : MarkedOrder G) {a b : S} (ab : C.lt a b) :
    ∃ d l h, l<h ∧ h≤d+1 ∧ C.lt a (G.mark d l) ∧ C.lt (G.mark d h) b := by
  obtain ⟨e,i,hi,ai,ib⟩ := C.between ab
  obtain ⟨f,j,hj,ij,jb⟩ := C.between ib
  obtain ⟨d,l,h,hl,hh,li,hj'⟩ := commonDenom C e i f j hi hj
  have sep : C.lt (G.mark d l) (G.mark d h) := li.symm ▸ hj'.symm ▸ ij
  exact ⟨d,l,h,Nat.lt_of_not_ge (fun wrong => C.incompatible sep ((sameRow C hh hl).mpr wrong)),
    hh,li.symm ▸ ai,hj'.symm ▸ jb⟩

/-- A supplied two-tick enclosure at each reciprocal precision. This
is regular numerical data for the input cells, independently of any
normalized histograms or claimed convergence of outputs. -/
structure RegularRows (C : MarkedOrder G) (x : X → S) where
  lower : Nat → X → Nat
  upper : Nat → X → Nat
  law : ∀ k i, lower k i ≤ k+1 ∧ upper k i ≤ k+1 ∧ upper k i ≤ lower k i+2 ∧
    C.le (G.mark k (lower k i)) (x i) ∧ C.le (x i) (G.mark k (upper k i))

private theorem dist (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

omit [DecidableEq X] in
/-- Any counts between the supplied cell bounds converge in every
relative order neighborhood. A and B may include endpoint observations. -/
theorem inside_converges (C : MarkedOrder G) (O : OrderLaws C) (x : X → S) (r : RegularRows C x)
    (i : X) (q : Nat → Nat) (inside : ∀ k, r.lower k i ≤ q k ∧ q k ≤ r.upper k i)
    (U : S → Prop) (box : Box C (x i) U) : ∃ T, ∀ k, T≤k → U (G.mark k (q k)) := by
  have control (d l h : Nat) (gap : l<h) (hh : h≤d+1) (k : Nat) (large : 2*(d+1)≤k) :
      (C.le (G.mark d h) (x i) → C.le (G.mark d l) (G.mark k (q k))) ∧
      (C.le (x i) (G.mark d l) → C.le (G.mark k (q k)) (G.mark d h)) := by
    obtain ⟨lv,hv,span,lx,xh⟩ := r.law k i
    obtain ⟨lq,qh⟩ := inside k
    have valid := Nat.le_trans qh hv
    have hl := Nat.le_trans (Nat.le_of_lt gap) hh
    have spread : l*(k+1)+2*(d+1) ≤ h*(k+1) := by
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans large (Nat.le_succ k)) _)
        ((Nat.succ_mul l (k+1)) ▸ Nat.mul_le_mul_right (k+1) gap)
    have width := Nat.mul_le_mul_right (d+1) span
    rw [dist] at width
    constructor
    · intro hx
      have limit := (C.markedOrder _ _ _ _ hh hv).mp (C.trans hx xh)
      exact (C.markedOrder _ _ _ _ hl valid).mpr (Nat.le_trans
        (cancelRight (Nat.le_trans spread (Nat.le_trans limit width))) (Nat.mul_le_mul_right _ lq))
    · intro xl
      have limit := (C.markedOrder _ _ _ _ lv hl).mp (C.trans lx xl)
      exact (C.markedOrder _ _ _ _ valid hh).mpr (Nat.le_trans (Nat.mul_le_mul_right _ qh)
        (Nat.le_trans width (Nat.le_trans (Nat.add_le_add_right limit _) spread)))
  generalize ex : x i = a at box
  induction box with
  | whole => exact ⟨0,fun _ _ => True.intro⟩
  | low p pa =>
    obtain ⟨d,l,h,gap,hh,pl,hx⟩ := gapRow C (ex.symm ▸ pa)
    exact ⟨2*(d+1),fun k k0 => O.lt_le pl ((control d l h gap hh k k0).1 (C.weak hx))⟩
  | high p ap =>
    obtain ⟨d,l,h,gap,hh,xl,hp⟩ := gapRow C (ex.symm ▸ ap)
    exact ⟨2*(d+1),fun k k0 => O.le_lt ((control d l h gap hh k k0).2 (C.weak xl)) hp⟩
  | meet _ _ hp hq =>
    obtain ⟨a,pa⟩ := hp; obtain ⟨b,pb⟩ := hq
    exact ⟨a+b,fun k large => ⟨pa k (Nat.le_trans (Nat.le_add_right _ _) large),
      pb k (Nat.le_trans (Nat.le_add_left _ _) large)⟩⟩

/-- Deterministic normalized histogram stream from the independent
two-tick integer enclosures. -/
def stream (C : MarkedOrder G) (x : X → S) (F : Accounting.Alphabet X) (r : RegularRows C x)
    (k : Nat) : Accounting.Hist X :=
  ⟨k+1,counts F.atoms (r.lower k) (r.upper k) (k+1)⟩

theorem regular_histograms (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op) (c : K) (F : Accounting.Alphabet X)
    (cover : ReadoutAccountingComposition.Partition B cell F.atoms B.top)
    (r : RegularRows C (fun i => R.read c (cell i))) :
    (∀ k, Accounting.Valid F (stream C _ F r k)) ∧
      ∀ i, i∈F.atoms → ∀ U, Box C (R.read c (cell i)) U →
        ∃ T, ∀ k, T≤k → U (G.mark k ((stream C _ F r k).num i)) := by
  have correct (k : Nat) : sumMass F.atoms (stream C _ F r k).num = k+1 ∧
      ∀ i, i∈F.atoms → r.lower k i ≤ (stream C _ F r k).num i ∧
        (stream C _ F r k).num i ≤ r.upper k i := by
    have bounds := partition_bounds C O J R c cover k (r.lower k) (r.upper k) (fun i _ =>
      let t := r.law k i
      ⟨t.1,t.2.1,t.2.2.2.1,t.2.2.2.2⟩)
    have total : k+1 ≤ sumMass F.atoms (r.upper k) := by
      apply Nat.le_of_not_gt
      intro small
      have h := Nat.le_of_lt small
      have back := bounds.2.2 h
      have beginAt : C.le (G.mark k (k+1)) (R.read c B.top) :=
        by
        rw [R.topRead]
        exact congrArg (fun a => C.le a G.top) (G.last k).symm ▸ C.refl G.top
      exact Nat.not_le_of_gt small ((sameRow C (Nat.le_refl _) h).mp (C.trans beginAt back))
    apply allocate F.atoms (fun i => Nat.le_of_eq (F.once i)) _ _ _ _ bounds.1 total
    intro i _
    obtain ⟨l,h,_,lx,xh⟩ := r.law k i
    exact (sameRow C l h).mp (C.trans lx xh)
  exact ⟨fun k => ⟨Nat.zero_lt_succ _,(sumAsMass _ _).trans (correct k).1⟩,fun i mem U b =>
    inside_converges C O _ r i _ (fun k => (correct k).2 i mem) U b⟩

open IntervalRealization
/-- Basic order neighborhoods on the native two-ray real interval. -/
inductive NativeBox (x : Name) : (Name → Prop) → Prop where
  | whole : NativeBox x (fun _ => True)
  | low (a : Name) : Apart a x → NativeBox x (Apart a)
  | high (a : Name) : Apart x a → NativeBox x (fun y => Apart y a)
  | meet {U V} : NativeBox x U → NativeBox x V → NativeBox x (fun y => U y ∧ V y)

private theorem apartCongr {x x' y y' : Name} (xx : Same x x') (yy : Same y y') :
    Apart x y → Apart x' y' := fun ⟨p,h,l⟩ => ⟨p,(order_iff_high _ _).mp xx.2 p h,yy.1 p l⟩
private theorem identical (x : Name) : Same x x := ⟨fun _ h => h,fun _ h => h⟩

theorem native_preimage (C : MarkedOrder G) (T : NativePresentation C) {x W}
    (nb : NativeBox (T.native x) W) : ∃ V, Box C x V ∧ ∀ y, V y → W (T.native y) := by
  generalize eqn : T.native x = t at nb
  induction nb with
  | whole => exact ⟨_,.whole,fun _ _ => True.intro⟩
  | low a ax =>
    obtain ⟨b,idb⟩ := T.covers a
    have bx := (T.strict b x).mp (apartCongr ⟨idb.2,idb.1⟩ (identical _) (eqn.symm ▸ ax))
    exact ⟨_,.low b bx,fun y h => apartCongr idb (identical _) ((T.strict b y).mpr h)⟩
  | high a xa =>
    obtain ⟨b,idb⟩ := T.covers a
    have xb := (T.strict x b).mp (apartCongr (identical _) ⟨idb.2,idb.1⟩ (eqn.symm ▸ xa))
    exact ⟨_,.high b xb,fun y h => apartCongr (identical _) idb ((T.strict y b).mpr h)⟩
  | meet _ _ iv iw =>
    obtain ⟨V,bv,v⟩ := iv
    obtain ⟨W,bw,w⟩ := iw
    exact ⟨_,.meet bv bw,fun y h => ⟨v y h.1,w y h.2⟩⟩

/-- The normalized approximation of an actual partition also hits every
native order box, using the very same visible refinement grid and chart. -/
theorem native_histogram (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (T : NativePresentation C) (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op)
    (c : K) (F : Accounting.Alphabet X) (cover : ReadoutAccountingComposition.Partition B cell F.atoms B.top)
    (W : X → Name → Prop) (boxes : ∀ i, i∈F.atoms → NativeBox (T.native (R.read c (cell i))) (W i)) :
    ∃ d, ∃ p : Accounting.Hist X, Accounting.Valid F p ∧ p.den=d+1 ∧
      ∀ i, i∈F.atoms → p.num i ≤ d+1 ∧ W i (T.native (G.mark d (p.num i))) := by
  apply histogram_of_bounds C O J R c F cover (fun i s => W i (T.native s))
  intro i mem
  obtain ⟨V,bv,v⟩ := native_preimage C T (boxes i mem)
  obtain ⟨d,l,h,hl,hh,lo,hi,win⟩ := boxBound C O bv
  exact ⟨d,l,h,hl,hh,lo,hi,fun y a b => v y (win y a b)⟩

private theorem center {C : MarkedOrder G} {x U} (b : Box C x U) : U x := by
  induction b with
  | whole => trivial
  | low _ h | high _ h => exact h
  | meet _ _ a b => exact ⟨a,b⟩

/-- Preserve any supplied face labels exactly, without deciding which of
the other readings are zero. A false label denotes zero, a true label one. -/
theorem faces_histogram (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op) (c : K) (F : Accounting.Alphabet X)
    (cover : ReadoutAccountingComposition.Partition B cell F.atoms B.top)
    (U : X → S → Prop) (boxes : ∀ i, i∈F.atoms → Box C (R.read c (cell i)) (U i))
    (tag : X → Option Bool)
    (bot : ∀ i, tag i=some false → R.read c (cell i)=G.bottom)
    (top : ∀ i, tag i=some true → R.read c (cell i)=G.top) :
    ∃ d, ∃ p : Accounting.Hist X, Accounting.Valid F p ∧ p.den=d+1 ∧
      ∀ i, i∈F.atoms → U i (G.mark d (p.num i)) ∧ (tag i=some false → p.num i=0) ∧
        (tag i=some true → p.num i=d+1) := by
  let pred := fun i y => U i y ∧ (tag i=some false → y=G.bottom) ∧ (tag i=some true → y=G.top)
  have bounds (i : X) (mem : i∈F.atoms) : ∃ d l h, Bound C (R.read c (cell i)) (pred i) d l h := by
    have atCenter := center (boxes i mem)
    cases lab : tag i with
    | none =>
      obtain ⟨d,l,h,hl,hh,lx,xh,ev⟩ := boxBound C O (boxes i mem)
      refine ⟨d,l,h,hl,hh,lx,xh,fun y ly yh => ⟨ev y ly yh,?_,?_⟩⟩
      · intro no; exact nomatch lab.symm.trans no
      · intro no; exact nomatch lab.symm.trans no
    | some b =>
      have fixed {t : S} (j : Nat) (hj : j≤0+1) (ej : G.mark 0 j=t)
          (v : R.read c (cell i)=t) : ∃ d l h, Bound C (R.read c (cell i)) (pred i) d l h := by
        have eqv := ej.trans v.symm
        refine ⟨0,j,j,hj,hj,?_,?_,?_⟩
        · exact congrArg (C.le (G.mark 0 j)) eqv ▸ C.refl _
        · exact congrArg (fun y => C.le y (G.mark 0 j)) eqv ▸ C.refl _
        · intro y ly yh
          have e := (C.antisymm yh ly).trans eqv
          exact ⟨e.symm ▸ atCenter,fun h => e.trans (bot i h),fun h => e.trans (top i h)⟩
      cases b with
      | false => exact fixed 0 (Nat.zero_le _) (G.first 0) (bot i lab)
      | true => exact fixed 1 (Nat.le_refl _) (G.last 0) (top i lab)
  obtain ⟨d,p,valid,den,h⟩ := histogram_of_bounds C O J R c F cover pred bounds
  refine ⟨d,p,valid,den,?_⟩
  intro i mem
  obtain ⟨hi,ui,zero,full⟩ := h i mem
  refine ⟨ui,fun lab => Nat.le_antisymm ?_ (Nat.zero_le _),
    fun lab => Nat.le_antisymm hi ?_⟩
  · have eqv := (zero lab).trans (G.first d).symm
    exact (sameRow C hi (Nat.zero_le _)).mp (congrArg (C.le (G.mark d (p.num i))) eqv ▸ C.refl _)
  · have eqv := (G.last d).trans (full lab).symm
    exact (sameRow C (Nat.le_refl _) hi).mp (congrArg (C.le (G.mark d (d+1))) eqv ▸ C.refl _)

/-- The realization of the observed cut in any native marked interval.
This uses the completed interval itself and requires no chart onto the
original source. -/
def value (C : MarkedOrder G) (g : NativeGrid) (x : S) := fill g (sourceCut C x)

private theorem embedding (C : MarkedOrder G) (g : NativeGrid) (x y : S) :
    NLE (value C g x) (value C g y) ↔ C.le x y :=
  (fill_order g _ _).trans (sourceCut_order C x y)

theorem value_mark (C : MarkedOrder G) (g : NativeGrid) (p : Probe) :
    Same (value C g (G.mark p.row p.num)) (g.mark p) := by
  have same := markPrincipal C p.row p.num p.valid
  have forth := (fill_order g _ _).mpr same.1
  have back := (fill_order g _ _).mpr same.2
  have lub := (fill_lub g (Principal p) (g.mark p)).mpr (fun a mem => (g.ordered a p).mpr mem.2)
  exact ⟨fun r l => lub r (forth r l),fun r l => back r ⟨p,⟨p.valid,Nat.le_refl _⟩,l⟩⟩

private theorem apartWeak {x y : Name} : Apart x y → NLE x y := by
  rintro ⟨p,xp,yp⟩ q xq
  exact y.down (Nat.le_of_not_gt (fun bad => x.disjoint xq (x.up (Nat.le_of_lt bad : LE p q) xp))) yp

private theorem strictMarks (C : MarkedOrder G) (g : NativeGrid) (p q : Probe) (pq : Apart (g.mark p) (g.mark q)) :
    C.lt (G.mark p.row p.num) (G.mark q.row q.num) := by
  obtain ⟨t,pt,qt⟩ := pq
  have sep : LT p q := Nat.lt_of_not_ge (fun wrong => (g.mark p).disjoint (((g.ordered q p).mpr wrong) t qt) pt)
  obtain ⟨m,pm,mq⟩ := interior sep
  cases C.locate (G.mark p.row p.num) _ _ _ _ m.valid q.valid mq with
  | inr ok => exact ok
  | inl bad => exact False.elim (Nat.not_le_of_gt pm ((C.markedOrder _ _ _ _ m.valid p.valid).mp bad))

/-- Pull native order boxes back along the dense marked source embedding.
The two inner grid marks yield strict source bounds using locatedness. -/
theorem value_preimage (C : MarkedOrder G) (O : OrderLaws C) (g : NativeGrid) {x W}
    (nb : NativeBox (value C g x) W) : ∃ V, Box C x V ∧ ∀ y, V y → W (value C g y) := by
  generalize eqn : value C g x = v at nb
  induction nb with
  | whole => exact ⟨_,.whole,fun _ _ => True.intro⟩
  | low a ax =>
    obtain ⟨p,ap,px⟩ := g.between (eqn.symm ▸ ax)
    obtain ⟨q,pq,qx⟩ := g.between px
    have qle := (embedding C g _ x).mp (fun t l => apartWeak qx t ((value_mark C g q).1 t l))
    have strict := O.lt_le (strictMarks C g p q pq) qle
    refine ⟨_,.low _ strict,?_⟩
    rintro y py
    obtain ⟨t,at',pt⟩ := ap
    exact ⟨t,at',(embedding C g _ y).mpr (C.weak py) t ((value_mark C g p).2 t pt)⟩
  | high a xa =>
    obtain ⟨q,xq,qa⟩ := g.between (eqn.symm ▸ xa)
    obtain ⟨p,xp,pq⟩ := g.between xq
    have ple := (embedding C g x _).mp (fun t l => (value_mark C g p).2 t (apartWeak xp t l))
    have strict := O.le_lt ple (strictMarks C g p q pq)
    refine ⟨_,.high _ strict,?_⟩
    rintro y yq
    obtain ⟨t,qt,at'⟩ := qa
    have le : NLE (value C g y) (g.mark q) := fun r l => (value_mark C g q).1 r
      ((embedding C g _ _).mpr (C.weak yq) r l)
    exact ⟨t,(order_iff_high _ _).mp le t qt,at'⟩
  | meet _ _ il ir =>
    obtain ⟨U,bu,l⟩ := il; obtain ⟨V,bv,r⟩ := ir
    exact ⟨_,.meet bu bv,fun y h => ⟨l y h.1,r y h.2⟩⟩

private theorem nativeBox_respects {x : Name} {U} (b : NativeBox x U) {y z : Name} (same : Same y z) :
    U y → U z := by
  induction b with
  | whole => exact fun h => h
  | low a _ => exact apartCongr (identical a) same
  | high a _ => exact fun h => apartCongr same (identical a) h
  | meet _ _ ih jh => exact fun h => ⟨ih h.1,jh h.2⟩

theorem filled_histogram (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (g : NativeGrid) (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join op)
    (c : K) (F : Accounting.Alphabet X) (cover : ReadoutAccountingComposition.Partition B cell F.atoms B.top)
    (W : X → Name → Prop) (boxes : ∀ i, i∈F.atoms → NativeBox (value C g (R.read c (cell i))) (W i)) :
    ∃ d, ∃ p : Accounting.Hist X, Accounting.Valid F p ∧ p.den=d+1 ∧
      ∀ i, i∈F.atoms → ∃ hi : p.num i ≤ d+1, W i (g.mark ⟨d,p.num i,hi⟩) := by
  have bounds (i : X) (mem : i∈F.atoms) :
      ∃ d l h, Bound C (R.read c (cell i)) (fun y => W i (value C g y)) d l h := by
    obtain ⟨V,bv,v⟩ := value_preimage C O g (boxes i mem)
    obtain ⟨d,l,h,hl,hh,lo,hi,win⟩ := boxBound C O bv
    exact ⟨d,l,h,hl,hh,lo,hi,fun y a b => v y (win y a b)⟩
  obtain ⟨d,p,valid,den,inside⟩ := histogram_of_bounds C O J R c F cover _ bounds
  refine ⟨d,p,valid,den,?_⟩
  intro i mem
  obtain ⟨hi,saw⟩ := inside i mem
  exact ⟨hi,nativeBox_respects (boxes i mem) (value_mark C g ⟨d,p.num i,hi⟩) saw⟩

end Edition.PartitionApproximation

#print axioms Edition.PartitionApproximation.Bound
#print axioms Edition.PartitionApproximation.boxBound
#print axioms Edition.PartitionApproximation.commonBoundsOf
#print axioms Edition.PartitionApproximation.commonBounds
#print axioms Edition.PartitionApproximation.Once
#print axioms Edition.PartitionApproximation.counts
#print axioms Edition.PartitionApproximation.allocate
#print axioms Edition.PartitionApproximation.partition_bounds
#print axioms Edition.PartitionApproximation.histogram_of_bounds
#print axioms Edition.PartitionApproximation.observed_histogram
#print axioms Edition.PartitionApproximation.RegularRows
#print axioms Edition.PartitionApproximation.inside_converges
#print axioms Edition.PartitionApproximation.stream
#print axioms Edition.PartitionApproximation.regular_histograms
#print axioms Edition.PartitionApproximation.NativeBox
#print axioms Edition.PartitionApproximation.native_preimage
#print axioms Edition.PartitionApproximation.native_histogram
#print axioms Edition.PartitionApproximation.faces_histogram
#print axioms Edition.PartitionApproximation.value
#print axioms Edition.PartitionApproximation.value_mark
#print axioms Edition.PartitionApproximation.value_preimage
#print axioms Edition.PartitionApproximation.filled_histogram
