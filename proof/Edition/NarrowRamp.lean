import Edition.SectionWeakMarkov
set_option genInjectivity false

namespace Edition.SectionWeakMarkov.Ramp
open OperationalContinuity PositiveSection PositiveSection.Dyadic

private def cap (a b : Nat) := if a ≤ b then a else b

private theorem cap_left (a b : Nat) : cap a b ≤ a := by
  unfold cap
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_ge ‹_›

private theorem cap_right (a b : Nat) : cap a b ≤ b := by
  unfold cap
  split
  · assumption
  · exact Nat.le_refl _

private theorem below_cap {u a b : Nat} (ua : u≤a) (ub : u≤b) : u≤cap a b := by
  unfold cap
  split <;> assumption

private theorem capMono (a : Nat) {b c : Nat} (bc : b≤c) : cap a b ≤ cap a c :=
  below_cap (cap_left _ _) (Nat.le_trans (cap_right _ _) bc)

private theorem capDouble (a b : Nat) : cap a b + cap a b = cap (a+a) (b+b) := by
  by_cases h : a ≤ b
  · unfold cap
    rw [ite_eq_left h,ite_eq_left (Nat.add_le_add h h)]
  · have k := Nat.lt_of_not_ge h
    have kk : b+b<a+a := Nat.add_lt_add_of_lt_of_le k (Nat.le_of_lt k)
    unfold cap
    rw [ite_eq_right h,ite_eq_right (Nat.not_le_of_lt kk)]

private theorem cap_id {a b : Nat} (h : b≤a) : cap a b = b :=
  Nat.le_antisymm (cap_right _ _) (below_cap h (Nat.le_refl _))

private def prependDigit (a : Nat) (read : Nat → Nat) : Nat → Nat
  | 0 => a
  | k+1 => read k

/-- The external fiber function s ↦ min(1,2^n s), directly on enclosure names. -/
def stretch (n : Nat) (x : Point) : Point where
  lo := fun k => cap (grid k) (x.lo (k+n))
  hi := fun k => cap (grid k) (x.hi (k+n))
  ordered := fun _ => capMono _ (x.ordered _)
  bounded := fun _ => cap_left _ _
  narrow := fun k => by
    by_cases h : grid k ≤ x.lo (k+n)
    · have eq : cap (grid k) (x.lo (k+n)) = grid k := ite_eq_left h
      rw [eq]
      exact Nat.le_trans (cap_left _ _) (Nat.le_add_right _ _)
    · rw [cap_id (Nat.le_of_not_ge h)]
      exact Nat.le_trans (cap_right _ _) (x.narrow _)
  lowerStep := fun k => by
    change cap (grid k) (x.lo (k+n)) + cap (grid k) (x.lo (k+n)) ≤ cap (grid k+grid k) (x.lo (k+1+n))
    rw [capDouble,Nat.succ_add]
    exact capMono _ (x.lowerStep _)
  upperStep := fun k => by
    change cap (grid k+grid k) (x.hi (k+1+n)) ≤ cap (grid k) (x.hi (k+n)) + cap (grid k) (x.hi (k+n))
    rw [capDouble,Nat.succ_add]
    exact capMono _ (x.upperStep _)

private def halve (x : Point) : Point where
  lo := prependDigit 0 x.lo
  hi := prependDigit 1 x.hi
  ordered := fun n => by cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact x.ordered k
  bounded := fun n => by cases n with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_trans (x.bounded _) (Nat.le_add_right _ _)
  narrow := fun n => by cases n with
    | zero => exact Nat.le_succ _
    | succ k => exact x.narrow k
  lowerStep := fun n => by cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact x.lowerStep k
  upperStep := fun n => by cases n with
    | zero => exact Nat.le_trans (x.bounded _) (Nat.le_succ _)
    | succ k => exact x.upperStep k

/-- Prefix n zero binary digits. The represented value is 2^(-n) s. -/
def shrink : Nat → Point → Point
  | 0,x => x
  | n+1,x => halve (shrink n x)

private theorem stripDigits (n k : Nat) (x : Point) :
    (shrink n x).lo (k+n) = x.lo k ∧ (shrink n x).hi (k+n) = x.hi k := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ih

theorem rightInverseDigits (n k : Nat) (x : Point) :
    (stretch n (shrink n x)).lo k = x.lo k ∧ (stretch n (shrink n x)).hi k = x.hi k := by
  change cap (grid k) ((shrink n x).lo (k+n)) = x.lo k ∧ cap (grid k) ((shrink n x).hi (k+n)) = x.hi k
  obtain ⟨lo,hi⟩ := stripDigits n k x
  rw [lo,hi]
  exact ⟨cap_id (Nat.le_trans (x.ordered _) (x.bounded _)), cap_id (x.bounded _)⟩

theorem monotone (n : Nat) : Monotone interval target (stretch n) := by
  intro x y le
  rintro ⟨k,bad⟩
  exact Nat.not_lt_of_ge (capMono (grid k) (sameLevelLe le (k+n))) bad

theorem reflects (n : Nat) : Reflect interval target (stretch n) := by
  rintro x y ⟨k,bad⟩
  exact ⟨k+n,Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (capMono (grid k) h) bad)⟩

theorem dense (n : Nat) : DenseRangeBetween interval target (stretch n) := by
  intro a b _ gap _
  obtain ⟨m,⟨i,lo⟩,⟨j,hi⟩⟩ := target.between gap
  refine ⟨shrink n m,⟨i,?_⟩,⟨j,?_⟩⟩
  · change a.hi i < (stretch n (shrink n m)).lo i
    rw [(rightInverseDigits n i m).1]
    exact lo
  · change (stretch n (shrink n m)).hi j < b.lo j
    rw [(rightInverseDigits n j m).2]
    exact hi

theorem continuousEach (n : Nat) : Continuous (stretch n) :=
  (continuous_iff_reflect (monotone n) (dense n)).mpr (reflects n)

theorem hiddenDigits {k n : Nat} (h : k < n) (x : Point) :
    (shrink n x).lo k = 0 ∧ (shrink n x).hi k = 1 := by
  induction n generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ h)

theorem zeroHigh (n k : Nat) : (stretch n zero).hi k = 0 :=
  cap_id (Nat.zero_le _)

theorem fixedOutputGap (n : Nat) : (stretch n zero).hi 0 < (stretch n (shrink n one)).lo 0 := by
  rw [zeroHigh,(rightInverseDigits n 0 one).1]
  exact Nat.lt_succ_self _

/-- Every radius contains a pair with the fixed unit output gap, for all
sufficiently late fibers. Each individual fiber remains continuous. -/
theorem unresolvedAtEveryRadius (r n : Nat) (late : r+2<n) :
    Ball r zero (shrink n one) ∧ ¬ Ball 0 (stretch n zero) (stretch n (shrink n one)) := by
  constructor
  · obtain ⟨lo,hi⟩ := hiddenDigits late one
    refine ⟨2,?_,?_⟩
    · rw [lo]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 3)
    · rw [hi]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right 2 2)
  · intro near
    obtain ⟨k,bad⟩ := upperBarrier (fixedOutputGap n) (Nat.le_refl 0) near
    exact Nat.not_lt_of_ge ((stretch n (shrink n one)).ordered k) bad

end Edition.SectionWeakMarkov.Ramp

#print axioms Edition.SectionWeakMarkov.Ramp.stretch
#print axioms Edition.SectionWeakMarkov.Ramp.shrink
#print axioms Edition.SectionWeakMarkov.Ramp.rightInverseDigits
#print axioms Edition.SectionWeakMarkov.Ramp.monotone
#print axioms Edition.SectionWeakMarkov.Ramp.reflects
#print axioms Edition.SectionWeakMarkov.Ramp.dense
#print axioms Edition.SectionWeakMarkov.Ramp.continuousEach
#print axioms Edition.SectionWeakMarkov.Ramp.hiddenDigits
#print axioms Edition.SectionWeakMarkov.Ramp.zeroHigh
#print axioms Edition.SectionWeakMarkov.Ramp.fixedOutputGap
#print axioms Edition.SectionWeakMarkov.Ramp.unresolvedAtEveryRadius
