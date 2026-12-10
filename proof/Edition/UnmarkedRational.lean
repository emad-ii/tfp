import Edition.UnmarkedPowers
set_option genInjectivity false

namespace Edition.UnmarkedRational
open PositiveSection.Dyadic UnmarkedInverse UnmarkedPowers


private theorem flip {x y : Point} (h : Equivalent x y) : Equivalent y x := ⟨h.2,h.1⟩
private theorem chain {x y z : Point} (h : Equivalent x y) (k : Equivalent y z) : Equivalent x z :=
  ⟨transLe h.1 k.1,transLe k.2 h.2⟩

def iter (L : Law) (x : Point) : Nat → Point
  | 0 => one
  | n+1 => power L x n

private theorem iterStep (L : Law) (x : Point) (n : Nat) :
    Equivalent (iter L x (n+1)) (L.op (iter L x n) x) := by
  cases n with
  | zero => exact flip (L.leftUnit x)
  | succ n => exact self _

private theorem iter_congr (L : Law) {x y : Point} (h : Equivalent x y) (n : Nat) :
    Equivalent (iter L x n) (iter L y n) := by
  induction n with
  | zero => exact self _
  | succ n ih => exact chain (iterStep _ _ _) (chain (joint_congr L ih h) (flip (iterStep _ _ _)))

theorem iter_add (L : Law) (x : Point) (m n : Nat) :
    Equivalent (iter L x (m+n)) (L.op (iter L x m) (iter L x n)) := by
  induction n with
  | zero => exact flip (L.rightUnit _)
  | succ n ih =>
    exact chain (iterStep L x (m+n)) (chain (joint_congr L ih (self x))
      (chain (L.associative _ _ _) (joint_congr L (self _) (flip (iterStep L x n)))))

theorem iter_mul (L : Law) (x : Point) (m n : Nat) :
    Equivalent (iter L (iter L x m) n) (iter L x (m*n)) := by
  induction n with
  | zero => exact self one
  | succ n ih =>
    rw [Nat.mul_succ]
    exact chain (iterStep L (iter L x m) n)
      (chain (joint_congr L ih (self _)) (flip (iter_add L x (m*n) m)))

/-- A positive exponent denominator is encoded by its predecessor. -/
def mark (L : Law) (a : Point) (m n : Nat) := iter L (root L a n) m

private def denominator (m n : Nat) := m*(n+1)+n

private theorem denEq (m n : Nat) : (m+1)*(n+1)=denominator m n+1 := by
  rw [Nat.succ_mul]
  rfl

private theorem commonRoot (L : Law) (a : Point) (n m : Nat) :
    Equivalent (root L a n) (iter L (root L a (denominator m n)) (m+1)) := by
  apply inverse_unique (power_strict L n)
  have e := iter_mul L (root L a (denominator m n)) (m+1) (n+1)
  rw [denEq m n] at e
  exact chain (power_root L a n) (flip (chain e (power_root L a _)))

private theorem otherRoot (L : Law) (a : Point) (n m : Nat) :
    Equivalent (root L a m) (iter L (root L a (denominator m n)) (n+1)) := by
  apply inverse_unique (power_strict L m)
  have e := iter_mul L (root L a (denominator m n)) (n+1) (m+1)
  rw [Nat.mul_comm (n+1) (m+1),denEq m n] at e
  exact chain (power_root L a m) (flip (chain e (power_root L a _)))

private theorem leftCommon (L : Law) (a : Point) (i n m : Nat) :
    Equivalent (mark L a i n) (mark L a ((m+1)*i) (denominator m n)) :=
  chain (iter_congr L (commonRoot L a n m) i) (iter_mul L _ (m+1) i)

private theorem rightCommon (L : Law) (a : Point) (j n m : Nat) :
    Equivalent (mark L a j m) (mark L a ((n+1)*j) (denominator m n)) :=
  chain (iter_congr L (otherRoot L a n m) j) (iter_mul L _ (n+1) j)

theorem presentation_independent (L : Law) (a : Point) {i n j m : Nat}
    (same : (m+1)*i = (n+1)*j) : Equivalent (mark L a i n) (mark L a j m) := by
  have left := leftCommon L a i n m
  rw [same] at left
  exact chain left (flip (rightCommon L a j n m))

theorem mark_compose (L : Law) (a : Point) (i n j m : Nat) :
    Equivalent (L.op (mark L a i n) (mark L a j m))
      (mark L a ((m+1)*i+(n+1)*j) (denominator m n)) :=
  chain (joint_congr L (leftCommon L a i n m) (rightCommon L a j n m))
    (flip (iter_add L _ _ _))

theorem mark_commute (L : Law) (a : Point) (i n j m : Nat) :
    Equivalent (L.op (mark L a i n) (mark L a j m)) (L.op (mark L a j m) (mark L a i n)) := by
  let c := root L a (denominator m n)
  have comm : Equivalent (L.op (iter L c ((m+1)*i)) (iter L c ((n+1)*j)))
        (L.op (iter L c ((n+1)*j)) (iter L c ((m+1)*i))) := by
    have sum := iter_add L c ((m+1)*i) ((n+1)*j)
    rw [Nat.add_comm ((m+1)*i) ((n+1)*j)] at sum
    exact chain (flip sum) (iter_add L c _ _)
  exact chain (joint_congr L (leftCommon L a i n m) (rightCommon L a j n m))
    (chain comm (joint_congr L (flip (rightCommon L a j n m)) (flip (leftCommon L a i n m))))

/-- Actual pointwise continuity turns an output gap into an input gap
for increasing maps, independently of any density hypothesis. -/
private theorem reflection {f : Point → Point} (inc : Increasing f) (cont : Continuous f)
    {x y : Point} (sep : Lt (f x) (f y)) : Lt x y := by
  obtain ⟨k,h⟩ := sep
  obtain ⟨r,keep⟩ := cont x k
  rcases nearOrApart r x y with near | lt | gt
  · have bad := upperBarrier h (Nat.le_refl _) (keep y near)
    exact False.elim ((self (f y)).1 bad)
  · exact lt
  · exact False.elim (interval.incompatible ⟨k,h⟩ (interval.weak (inc gt)))

theorem root_interior (L : Law) {a : Point} (low : Lt zero a) (high : Lt a one) (n : Nat) :
    Lt zero (root L a n) ∧ Lt (root L a n) one := by
  have inverse := power_root L a n
  exact ⟨reflection (power_strict L n) (power_continuous L n)
    (interval.leLt (power_zero L n).1 (interval.ltLe low inverse.2)),
    reflection (power_strict L n) (power_continuous L n)
      (interval.leLt inverse.1 (interval.ltLe high (power_one L n).2))⟩

private theorem strictStep (L : Law) {x : Point} (lo : Lt zero x) (hi : Lt x one) (i : Nat) :
    Lt (iter L x (i+1)) (iter L x i) := by
  cases i with
  | zero => exact hi
  | succ j =>
    exact interval.ltLe (L.rightStrict (power_positive L lo j) hi) (L.rightUnit _).1

private theorem anti (L : Law) {x : Point} (lo : Lt zero x) (hi : Lt x one)
    {i j : Nat} (lt : i<j) : Lt (iter L x j) (iter L x i) := by
  induction lt with
  | refl => exact strictStep L lo hi _
  | step _ ih => exact interval.ltLe (strictStep L lo hi _) (interval.weak ih)

theorem mark_strict_iff (L : Law) {a : Point} (lo : Lt zero a) (hi : Lt a one)
    (i n j m : Nat) : Lt (mark L a i n) (mark L a j m) ↔ (n+1)*j < (m+1)*i := by
  let c := root L a (denominator m n)
  have b := root_interior L lo hi (denominator m n)
  have left := leftCommon L a i n m
  have right := rightCommon L a j n m
  constructor
  · intro sep
    by_cases rev : (m+1)*i < (n+1)*j
    · have opp := interval.leLt right.1 (interval.ltLe (anti L b.1 b.2 rev) left.2)
      exact False.elim (interval.incompatible sep (interval.weak opp))
    · have neq : (m+1)*i ≠ (n+1)*j := fun eq => (presentation_independent L a eq).2 sep
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt rev) (fun eq => neq eq.symm)
  · intro lt
    exact interval.leLt left.1 (interval.ltLe (anti L b.1 b.2 lt) right.2)

/-- Positive finite crossing for successive powers of one interior base. -/
def Archimedean (L : Law) : Prop := ∀ a, Lt zero a → Lt a one →
  ∀ y, Lt zero y → ∃ n, Lt (power L a n) y

def DensePowers (L : Law) : Prop := ∀ a, Lt zero a → Lt a one →
  ∀ {x y}, Lt x y → ∃ i n, Lt x (mark L a i n) ∧ Lt (mark L a i n) y

private theorem section_cont (L : Law) (b : Point) : Continuous (L.op b) := by
  intro x t
  obtain ⟨r,s,keep⟩ := L.continuous b x t
  exact ⟨s,fun q near => keep b q (ballSelf r b) near⟩

private theorem small_step (L : Law) (arch : Archimedean L) {a x b : Point}
    (apos : Lt zero a) (gap : Lt x b) : ∃ n, Lt x (L.op b (root L a n)) := by
  have bp := interval.leLt (interval.least x) gap
  obtain ⟨v,xv,vb⟩ := target.between gap
  have cv := section_cont L b
  have inc : Increasing (L.op b) := L.rightStrict bp
  let botV := transLe (L.rightZero b).1 (interval.least v)
  let topV := transLe (interval.weak vb) (L.rightUnit b).2
  let c := inverseName (L.op b) inc v botV topV
  have yc := inverse_spec (L.op b) inc cv v botV topV
  have cp : Lt zero c := reflection inc cv
    (interval.leLt (L.rightZero b).1 (interval.ltLe (interval.leLt (interval.least x) xv) yc.2))
  have ct : Lt c one := reflection inc cv
    (interval.leLt yc.1 (interval.ltLe vb (L.rightUnit b).2))
  obtain ⟨n,cross⟩ := arch c cp ct a apos
  have small : Lt c (root L a n) := reflection (power_strict L n) (power_continuous L n)
    (interval.ltLe cross (power_root L a n).2)
  exact ⟨n,interval.ltLe xv (transLe yc.2 (interval.weak (inc small)))⟩

private theorem walk (L : Law) {r x b y : Point} (step : Lt x (L.op b r)) (byGap : Lt b y)
    (k : Nat) : (∃ i, Lt x (iter L r i) ∧ Lt (iter L r i) y) ∨ Le b (iter L r k) := by
  induction k with
  | zero => exact Or.inr (interval.greatest _)
  | succ k ih =>
    rcases ih with done | above
    · exact Or.inl done
    · have lower : Lt x (iter L r (k+1)) :=
        interval.ltLe step (transLe (left_weak L above) (iterStep L r k).2)
      rcases target.locate byGap (iter L r (k+1)) with next | below
      · exact Or.inr (interval.weak next)
      · exact Or.inl ⟨k+1,lower,below⟩

theorem dense_of_archimedean (L : Law) (arch : Archimedean L) : DensePowers L := by
  intro a apos atop x y xy
  obtain ⟨b,xb,byGap⟩ := target.between xy
  obtain ⟨n,step⟩ := small_step L arch apos xb
  have ri := root_interior L apos atop n
  obtain ⟨k,cross⟩ := arch (root L a n) ri.1 ri.2 b (interval.leLt (interval.least x) xb)
  rcases walk L step byGap (k+1) with ⟨i,lo,hi⟩ | fail
  · exact ⟨i,n,lo,hi⟩
  · exact False.elim (fail cross)

theorem archimedean_iff_dense (L : Law) : Archimedean L ↔ DensePowers L := by
  refine ⟨dense_of_archimedean L,?_⟩
  intro dense a apos atop y ypos
  obtain ⟨i,n,_,hit⟩ := dense a apos atop ypos
  have cross : (0+1)*i < (n+1)*(i+1) := by
    rw [Nat.one_mul,Nat.succ_mul]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_left _ _)
  have sep := (mark_strict_iff L apos atop (i+1) 0 i n).mpr cross
  have id := iter_congr L (power_root L a 0) (i+1)
  exact ⟨i,interval.leLt id.2 (interval.ltLe sep (interval.weak hit))⟩

end Edition.UnmarkedRational

#print axioms Edition.UnmarkedRational.iter
#print axioms Edition.UnmarkedRational.iter_add
#print axioms Edition.UnmarkedRational.iter_mul
#print axioms Edition.UnmarkedRational.mark
#print axioms Edition.UnmarkedRational.presentation_independent
#print axioms Edition.UnmarkedRational.mark_compose
#print axioms Edition.UnmarkedRational.mark_commute
#print axioms Edition.UnmarkedRational.root_interior
#print axioms Edition.UnmarkedRational.mark_strict_iff
#print axioms Edition.UnmarkedRational.Archimedean
#print axioms Edition.UnmarkedRational.DensePowers
#print axioms Edition.UnmarkedRational.dense_of_archimedean
#print axioms Edition.UnmarkedRational.archimedean_iff_dense
