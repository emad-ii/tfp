import Edition.MeasuredDistributivity
set_option genInjectivity false
namespace Edition.RationalSection
open Probability OperationalJoin

universe u v w
variable {S : Type u} {G : Grid S}
variable (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
variable (g : S → S) (maps : ∀ {x y r}, G.join x y r → G.join (g x) (g y) (g r))

include O J

private theorem monotone_sum {a b c x y z : S} (h : G.join a b c) (k : G.join x y z)
    (ax : C.le a x) (by' : C.le b y) : C.le c z := by
  apply (result_lub C O J h z).mpr
  intro d i j ia jb
  exact (result_lub C O J k z).mp (C.refl z) d i j
    ⟨ia.1,C.trans ia.2 ax⟩ ⟨jb.1,C.trans jb.2 by'⟩

include maps

/-- A rational lower probe of the image of one tick accumulates at every step.
The actual join forces the capacity bound as well as the order bound. -/
theorem lower_steps (e q k : Nat) (hk : k ≤ q+1)
    (low : C.le (G.mark q k) (g (G.mark e 1))) (n : Nat) (hn : n ≤ e+1) :
    k*n ≤ q+1 ∧ C.le (G.mark q (k*n)) (g (G.mark e n)) := by
  induction n with
  | zero =>
    exact ⟨Nat.zero_le _, (G.first q).symm ▸ C.bottom_le _⟩
  | succ n ih =>
    obtain ⟨cap, small⟩ := ih (Nat.le_trans (Nat.le_succ _) hn)
    have j := maps (G.step e n hn)
    have can := J.cap cap hk (J.down ⟨_,j⟩ small low)
    rw [Nat.mul_succ]
    exact ⟨can,(result_lub C O J j _).mp (C.refl _) q _ k ⟨cap,small⟩ ⟨hk,low⟩⟩

private theorem bottom_image : g G.bottom = G.bottom := by
  apply C.antisymm _ (C.bottom_le _)
  apply C.closedOrder
  intro pos
  obtain ⟨q,k,hk,bk,ku⟩ := C.between pos
  have markPos : 0 < k := by
    cases k with
    | zero => exact (C.incompatible bk ((G.first q).symm ▸ C.refl _)).elim
    | succ k => exact Nat.zero_lt_succ _
  have zz : G.join G.bottom G.bottom G.bottom := by
    have j := J.insert (d := 0) (i := 0) (j := 0) (Nat.zero_le _)
    change G.join (G.mark 0 0) (G.mark 0 0) (G.mark 0 0) at j
    rw [G.first] at j
    exact j
  have over := (lower_steps C O J (fun _ => g G.bottom) (fun _ => maps zz)
    (q+1) q k hk (C.weak ku) (q+2) (Nat.le_refl _)).1
  have impossible := Nat.le_trans (Nat.le_mul_of_pos_left (q+2) markPos) over
  exact Nat.not_succ_le_self _ impossible

/-- An upper probe accumulates as long as its prescribed rational multiples fit. -/
theorem upper_steps (e q k : Nat) (high : C.le (g (G.mark e 1)) (G.mark q k))
    (n : Nat) (hn : n ≤ e+1) (fits : k*n ≤ q+1) :
    C.le (g (G.mark e n)) (G.mark q (k*n)) := by
  induction n with
  | zero =>
    change C.le (g (G.mark e 0)) (G.mark q 0)
    rw [G.first, G.first, bottom_image C O J g maps]
    exact C.refl _
  | succ n ih =>
    rw [Nat.mul_succ] at fits ⊢
    have prev := ih (Nat.le_trans (Nat.le_succ _) hn) (Nat.le_trans (Nat.le_add_right _ _) fits)
    exact monotone_sum C O J (maps (G.step e n hn)) (J.insert fits) prev high

omit O J maps

private theorem rowDen (d e : Nat) : (d*(e+1)+e)+1 = (d+1)*(e+1) := by
  rw [Nat.succ_mul,Nat.add_assoc]

private theorem cross (d e k : Nat) : k*((d*(e+1)+e)+1) = (k*(e+1))*(d+1) := by
  rw [rowDen, Nat.mul_comm (d+1) (e+1), Arithmetic.mul_assoc]

include O J maps

/-- The image of a subdivision tick is forced by the section's top mark.
A strictly intermediate rational probe would give an incompatible value at top. -/
theorem tick (d i e : Nat) (hi : i ≤ d+1) (unit : g G.top = G.mark d i) :
    g (G.mark e 1) = G.mark (d*(e+1)+e) i := by
  let D := d*(e+1)+e
  have index : i ≤ D+1 := (rowDen d e).symm ▸
    Nat.le_trans hi (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ e))
  have finish : g (G.mark e (e+1)) = G.mark d i := (congrArg g (G.last e)).trans unit
  apply C.antisymm (C.closedOrder ?_) (C.closedOrder ?_)
  · intro larger
    obtain ⟨q,k,hk,target_lt,small⟩ := C.between larger
    obtain ⟨valid,low⟩ := lower_steps C O J g maps e q k hk (C.weak small) (e+1) (Nat.le_refl _)
    rw [finish] at low
    have bound := (C.markedOrder _ _ _ _ valid hi).mp low
    exact C.incompatible target_lt ((C.markedOrder _ _ _ _ hk index).mpr
      ((cross d e k).symm ▸ bound))
  · intro smaller
    obtain ⟨q,k,hk,large,lt_target⟩ := C.between smaller
    have bound := (C.markedOrder _ _ _ _ hk index).mp (C.weak lt_target)
    change k*((d*(e+1)+e)+1) ≤ i*(q+1) at bound
    rw [cross] at bound
    have capBound := Nat.le_trans bound (Nat.mul_le_mul_right (q+1) hi)
    rw [Nat.mul_comm (d+1) (q+1)] at capBound
    have valid := Nat.le_of_mul_le_mul_right capBound (Nat.zero_lt_succ d)
    have high := upper_steps C O J g maps e q k (C.weak large) (e+1) (Nat.le_refl _) valid
    rw [finish] at high
    have back := (C.markedOrder _ _ _ _ hi valid).mp high
    exact C.incompatible lt_target ((C.markedOrder _ _ _ _ index hk).mpr
      ((cross d e k).symm ▸ back))

/-- Rational coordinates for an arbitrary right-unit section preserving the
actual partial join. Both inputs may be zero or top; denominators may differ. -/
theorem section_table (d i e j : Nat) (hi : i ≤ d+1) (hj : j ≤ e+1)
    (unit : g G.top = G.mark d i) :
    g (G.mark e j) = G.mark (d*(e+1)+e) (i*j) := by
  let D := d*(e+1)+e
  have index : i ≤ D+1 := (rowDen d e).symm ▸
    Nat.le_trans hi (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ e))
  have one := tick C O J g maps d i e hi unit
  have fit : i*j ≤ D+1 := (rowDen d e).symm ▸ Nat.mul_le_mul hi hj
  apply C.antisymm
  · apply upper_steps C O J g maps e D i _ j hj fit
    rw [one]
    exact C.refl _
  · apply (lower_steps C O J g maps e D i index _ j hj).2
    rw [one]
    exact C.refl _

omit maps

theorem table (f : S → S → S) (unit : ∀ x, f x G.top = x)
    (preserve : ∀ z {x y r}, G.join x y r → G.join (f z x) (f z y) (f z r)) :
    ∀ d i e j, i ≤ d+1 → j ≤ e+1 →
      f (G.mark d i) (G.mark e j) = G.mark (d*(e+1)+e) (i*j) :=
  fun d i e j hi hj => section_table C O J _ (preserve _) d i e j hi hj (unit _)

open OperationalProduct
theorem actual_table {E : Type v} {K : Type w} {B : OperationalReadout.Events E} {f : S → S → S}
    (R : OperationalReadout.Raw (K := K) B G.bottom G.top G.join f)
    (F : Sections C O f) (D : JointReadings R (topology C O)) :
    ∀ d i e j, i ≤ d+1 → j ≤ e+1 →
      f (G.mark d i) (G.mark e j) = G.mark (d*(e+1)+e) (i*j) :=
  table C O J f (rightUnit C O R F D) (distributes C O J R F D)

end Edition.RationalSection

#print axioms Edition.RationalSection.lower_steps
#print axioms Edition.RationalSection.upper_steps
#print axioms Edition.RationalSection.tick
#print axioms Edition.RationalSection.section_table
#print axioms Edition.RationalSection.table
#print axioms Edition.RationalSection.actual_table
