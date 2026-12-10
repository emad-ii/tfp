import Edition.NatArithmetic

/-! Calibration of a point score on every strictly positive rational reference
mass up to one, with arbitrary denominator. The conclusion describes every
rational cut of the normalized logarithmic score by integer arithmetic. -/
namespace Edition.PointScore

structure Mass where
  num : Nat
  den : Nat
  positive : 0 < num
  bounded : num ≤ den

def Mass.one : Mass := ⟨1,1,Nat.zero_lt_succ _,Nat.le_refl _⟩
def Mass.half : Mass := ⟨1,2,Nat.zero_lt_succ _,Nat.le_succ _⟩
def Mass.mul (x y : Mass) : Mass :=
  ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.positive y.positive,
    Nat.mul_le_mul x.bounded y.bounded⟩
def Mass.pow (x : Mass) : Nat → Mass
  | 0 => Mass.one
  | n+1 => (x.pow n).mul x

def Mass.same (x y : Mass) : Prop := x.num*y.den = x.den*y.num
def Mass.below (x y : Mass) : Prop := x.num*y.den < x.den*y.num

/-- y/x for y<x, kept as an unreduced pair. -/
def Mass.factor {x y : Mass} (h : y.below x) : Mass :=
  ⟨y.num*x.den, y.den*x.num, Nat.mul_pos y.positive (Nat.lt_of_lt_of_le x.positive x.bounded),
    Nat.le_of_lt h⟩

theorem Mass.mul_factor {x y : Mass} (h : y.below x) :
    (x.mul (Mass.factor h)).same y := by
  change x.num * (y.num*x.den) * y.den = x.den * (y.den*x.num) * y.num
  let a := x.num
  let b := y.num
  let c := x.den
  let d := y.den
  change a*(b*c)*d = c*(d*a)*b
  calc
    a*(b*c)*d = (a*b)*(c*d) := by rw [← Edition.Arithmetic.mul_assoc a b c, Edition.Arithmetic.mul_assoc (a*b) c d]
    _ = (c*d)*(a*b) := Nat.mul_comm _ _
    _ = c*(d*(a*b)) := Edition.Arithmetic.mul_assoc _ _ _
    _ = c*((d*a)*b) := congrArg (fun t => c*t) (Edition.Arithmetic.mul_assoc d a b).symm
    _ = c*(d*a)*b := (Edition.Arithmetic.mul_assoc _ _ _).symm

/-- Ordered additive scores need only strict growth under a positive increment.
All carrier operations and laws are explicit. -/
structure Grade (G : Type) where
  zero : G
  add : G → G → G
  lt : G → G → Prop
  irrefl : ∀ g, ¬ lt g g
  asymm : ∀ {g h}, lt g h → ¬ lt h g
  growth : ∀ g d, lt zero d → lt g (add g d)

def Grade.times {G : Type} (K : Grade G) (g : G) : Nat → G
  | 0 => K.zero
  | n+1 => K.add (K.times g n) g

/-- The released point score obeys a product law, vanishes at certainty and
is positive away from certainty. Rational reps must give the same score. -/
structure Readout {G : Type} (K : Grade G) where
  score : Mass → G
  congr : ∀ {x y}, x.same y → score x = score y
  unit : score Mass.one = K.zero
  product : ∀ x y, score (x.mul y) = K.add (score x) (score y)
  positive : ∀ x, x.num < x.den → K.lt K.zero (score x)

theorem strict_reverse {G : Type} {K : Grade G} (r : Readout K) {x y : Mass}
    (h : y.below x) : K.lt (r.score x) (r.score y) := by
  have d := r.positive (Mass.factor h) h
  have e := (r.product x (Mass.factor h)).symm.trans (r.congr (Mass.mul_factor h))
  exact e ▸ K.growth (r.score x) (r.score (Mass.factor h)) d

theorem compare_iff {G : Type} {K : Grade G} (r : Readout K) (x y : Mass) :
    K.lt (r.score x) (r.score y) ↔ y.below x := by
  constructor
  · intro h
    match Nat.lt_trichotomy (y.num*x.den) (y.den*x.num) with
    | .inl lo => exact lo
    | .inr (.inl eq) =>
      have same : r.score y = r.score x := r.congr eq
      exact (K.irrefl _ (same ▸ h)).elim
    | .inr (.inr hi) =>
      have opp : x.below y := by
        change x.num*y.den < x.den*y.num
        rw [Nat.mul_comm x.num y.den,Nat.mul_comm x.den y.num]
        exact hi
      exact (K.asymm h (strict_reverse r opp)).elim
  · exact strict_reverse r

theorem pow_score {G : Type} {K : Grade G} (r : Readout K) (x : Mass) (n : Nat) :
    r.score (x.pow n) = K.times (r.score x) n := by
  induction n with
  | zero => exact r.unit
  | succ n ih =>
    exact (r.product (x.pow n) x).trans (congrArg (fun t => K.add t (r.score x)) ih)

theorem power_components (x : Mass) (n : Nat) :
    (x.pow n).num = x.num ^ n ∧ (x.pow n).den = x.den ^ n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    exact ⟨congrArg (fun t => t*x.num) ih.1,congrArg (fun t => t*x.den) ih.2⟩

/-- m times the half-mass score is below n times the x-score precisely when
x^n < (1/2)^m. This computes the cut by integer comparison, independent of
the scoring carrier. The statement also handles m=0, n=0, and mass one. -/
theorem normalized_log_cut {G : Type} {K : Grade G} (r : Readout K)
    (x : Mass) (m n : Nat) :
    K.lt (K.times (r.score Mass.half) m) (K.times (r.score x) n) ↔
      x.num^n * 2^m < x.den^n := by
  rw [← pow_score r Mass.half m, ← pow_score r x n]
  apply (compare_iff r (Mass.half.pow m) (x.pow n)).trans
  change (x.pow n).num * (Mass.half.pow m).den < (x.pow n).den * (Mass.half.pow m).num ↔ _
  rw [(power_components x n).1,(power_components x n).2,
    (power_components Mass.half m).1,(power_components Mass.half m).2]
  change x.num^n * 2^m < x.den^n * 1^m ↔ _
  rw [Nat.one_pow, Nat.mul_one]

theorem same_normalized_cut {G H : Type} {K : Grade G} {J : Grade H}
    (r : Readout K) (s : Readout J) (x : Mass) (m n : Nat) :
    K.lt (K.times (r.score Mass.half) m) (K.times (r.score x) n) ↔
    J.lt (J.times (s.score Mass.half) m) (J.times (s.score x) n) :=
  (normalized_log_cut r x m n).trans (normalized_log_cut s x m n).symm

end Edition.PointScore

#print axioms Edition.PointScore.Mass.mul_factor
#print axioms Edition.PointScore.strict_reverse
#print axioms Edition.PointScore.compare_iff
#print axioms Edition.PointScore.pow_score
#print axioms Edition.PointScore.power_components
#print axioms Edition.PointScore.normalized_log_cut
#print axioms Edition.PointScore.same_normalized_cut
