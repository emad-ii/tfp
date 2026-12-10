import Edition.UnmarkedInverse
set_option genInjectivity false
namespace Edition.UnmarkedPowers
open PositiveSection.Dyadic UnmarkedInverse

/-- Original §9.5 hypotheses in the actual unit-interval name presentation.
Equations mean equality of represented values. -/
structure Law where
  op : Point → Point → Point
  continuous : JointContinuous op
  associative : ∀ x y z, Equivalent (op (op x y) z) (op x (op y z))
  rightUnit : ∀ x, Equivalent (op x one) x
  leftUnit : ∀ x, Equivalent (op one x) x
  rightZero : ∀ x, Equivalent (op x zero) zero
  leftStrict : ∀ {y}, Lt zero y → Increasing (fun x => op x y)
  rightStrict : ∀ {x}, Lt zero x → Increasing (op x)

theorem self (x : Point) : Equivalent x x :=
  (equivalent_iff_allBalls).mpr (fun r => ballSelf r x)

theorem transLe {a b c : Point} (h : Le a b) (k : Le b c) : Le a c :=
  fun rev => h (interval.leLt k rev)

theorem joint_congr (L : Law) {x y a b : Point} (h : Equivalent x y) (k : Equivalent a b) :
    Equivalent (L.op x a) (L.op y b) := by
  apply equivalent_iff_allBalls.mpr
  intro t
  obtain ⟨r,s,near⟩ := L.continuous x a t
  exact near y b (equivalent_iff_allBalls.mp h r) (equivalent_iff_allBalls.mp k s)

theorem left_weak (L : Law) {x y z : Point} (xy : Le x y) : Le (L.op x z) (L.op y z) := by
  intro bad
  have ifPos (pos : Lt zero z) : False := by
    have nxy : ¬ Lt x y := fun h => interval.incompatible (L.leftStrict pos h) (interval.weak bad)
    exact (joint_congr L ⟨xy,nxy⟩ (self z)).1 bad
  have z0 : Equivalent z zero := ⟨ifPos,interval.least _⟩
  have lx := (joint_congr L (self x) z0).1
  have ry := (joint_congr L (self y) z0).2
  exact (transLe lx (transLe (L.rightZero x).1 (transLe (L.rightZero y).2 ry))) bad

private theorem positive (L : Law) {x y : Point} (hx : Lt zero x) (hy : Lt zero y) :
    Lt zero (L.op x y) := interval.leLt (L.rightZero x).2 (L.rightStrict hx hy)

/-- The index n denotes the positive power n+1. -/
def power (L : Law) (x : Point) : Nat → Point
  | 0 => x
  | n+1 => L.op (power L x n) x

theorem power_positive (L : Law) {x : Point} (hx : Lt zero x) (n : Nat) : Lt zero (power L x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact positive L ih hx

theorem power_strict (L : Law) (n : Nat) : Increasing (fun x => power L x n) := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro x y xy
    have y0 := interval.leLt (interval.least x) xy
    exact interval.leLt (left_weak L (interval.weak (ih xy)))
      (L.rightStrict (power_positive L y0 n) xy)

theorem power_continuous (L : Law) (n : Nat) : Continuous (fun x => power L x n) := by
  induction n with
  | zero => exact fun _ t => ⟨t,fun _ h => h⟩
  | succ n ih =>
    intro x t
    obtain ⟨r,s,keep⟩ := L.continuous (power L x n) x t
    obtain ⟨i,inside⟩ := ih x r
    exact ⟨i+s,fun p h => keep _ _ (inside p (ballWeaken (Nat.le_add_right _ _) h))
      (ballWeaken (Nat.le_add_left _ _) h)⟩

theorem power_zero (L : Law) (n : Nat) : Equivalent (power L zero n) zero := by
  cases n with
  | zero => exact self _
  | succ n => exact L.rightZero _

theorem power_one (L : Law) (n : Nat) : Equivalent (power L one n) one := by
  induction n with
  | zero => exact self _
  | succ n ih =>
    have id := L.rightUnit (power L one n)
    exact ⟨transLe id.1 ih.1,transLe ih.2 id.2⟩

/-- Concrete inverse of the positive-power map on every named target,
including zero and one. -/
def root (L : Law) (y : Point) (n : Nat) : Point :=
  inverseName (fun x => power L x n) (power_strict L n) y
    (transLe (power_zero L n).1 (interval.least y)) (transLe (interval.greatest y) (power_one L n).2)

theorem power_root (L : Law) (y : Point) (n : Nat) : Equivalent (power L (root L y n) n) y :=
  inverse_spec _ _ (power_continuous L n) y _ _

theorem root_power (L : Law) (x : Point) (n : Nat) : Equivalent (root L (power L x n) n) x :=
  inverse_unique (power_strict L n) (power_root L (power L x n) n)

theorem root_unique (L : Law) {x y : Point} (n : Nat) (h : Equivalent (power L x n) y) :
    Equivalent x (root L y n) := by
  have g := power_root L y n
  exact inverse_unique (power_strict L n) ⟨transLe h.1 g.2, transLe g.1 h.2⟩

end Edition.UnmarkedPowers

#print axioms Edition.UnmarkedPowers.Law
#print axioms Edition.UnmarkedPowers.self
#print axioms Edition.UnmarkedPowers.transLe
#print axioms Edition.UnmarkedPowers.joint_congr
#print axioms Edition.UnmarkedPowers.left_weak
#print axioms Edition.UnmarkedPowers.power
#print axioms Edition.UnmarkedPowers.power_positive
#print axioms Edition.UnmarkedPowers.power_strict
#print axioms Edition.UnmarkedPowers.power_continuous
#print axioms Edition.UnmarkedPowers.power_zero
#print axioms Edition.UnmarkedPowers.power_one
#print axioms Edition.UnmarkedPowers.root
#print axioms Edition.UnmarkedPowers.power_root
#print axioms Edition.UnmarkedPowers.root_power
#print axioms Edition.UnmarkedPowers.root_unique
