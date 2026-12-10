import Edition.LogOrder
set_option genInjectivity false

namespace Edition.RationalDual
open Optimization
open Arithmetic (mul_assoc)
universe u
variable {X : Type u}

def tilt (p m : X → Nat) (i : X) : Nat := p i*m i

/-- Raw exponential of Q times the normalized logarithmic multiplier test.
Here Q is the candidate total, P the reference total and Z the tilted total. -/
def panel (xs : List X) (q p m : X → Nat) : Ratio :=
  ⟨weightProduct xs q m * (sumMass xs p)^(sumMass xs q),
   (sumMass xs (tilt p m))^(sumMass xs q)⟩

private theorem leftComm (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]

private theorem weight_tilt (xs : List X) (q p m : X → Nat) :
    weightProduct xs q (tilt p m) = weightProduct xs q p * weightProduct xs q m := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (p i*m i)^q i * weightProduct xs q (tilt p m) =
      (p i^q i * weightProduct xs q p)*(m i^q i * weightProduct xs q m)
    rw [product_power,ih,shuffle]

private theorem sum_congr (xs : List X) (a b : X → Nat) (eq : ∀ i, i∈xs → a i=b i) :
    sumMass xs a = sumMass xs b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change a i + sumMass xs a = b i + sumMass xs b
    rw [eq i (.head _),ih (fun k hk => eq k (.tail _ hk))]

private theorem tilt_grows (xs : List X) (p m : X → Nat) (hm : ∀ i, i∈xs → 0<m i) :
    sumMass xs p ≤ sumMass xs (tilt p m) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (hm i (.head _)))
      (ih (fun k hk => hm k (.tail _ hk)))

/-- Both sides of the dual comparison have the same strictly positive
factor P^Q multiplying the two coordinates of the tilted KL code. -/
theorem cross_products (xs : List X) (q p m : X → Nat) :
    (panel xs q p m).numerator*(cost xs q p).denominator =
       (sumMass xs p)^(sumMass xs q)*(cost xs q (tilt p m)).denominator ∧
    (cost xs q p).numerator*(panel xs q p m).denominator =
       (sumMass xs p)^(sumMass xs q)*(cost xs q (tilt p m)).numerator := by
  dsimp only [panel,cost]
  rw [weight_tilt]
  constructor
  · conv => lhs; simp only [mul_assoc,Nat.mul_comm,leftComm]
    all_goals conv => rhs; simp only [mul_assoc,Nat.mul_comm,leftComm]
  · conv => lhs; simp only [mul_assoc,Nat.mul_comm,leftComm]
    all_goals conv => rhs; simp only [mul_assoc,Nat.mul_comm,leftComm]

theorem dual_bound (xs : List X) (q p m : X → Nat) (hq : 0<sumMass xs q)
    (hp : 0<sumMass xs p) (hm : ∀ i, i∈xs → 0<m i) :
    (panel xs q p m).below (cost xs q p) := by
  unfold Ratio.below
  rw [(cross_products xs q p m).1,(cross_products xs q p m).2]
  exact Nat.mul_le_mul_left _ (RationalGibbs.cost_nonneg xs q _ hq
    (Nat.lt_of_lt_of_le hp (tilt_grows xs p m hm)))

theorem equality_iff (xs : List X) (q p m : X → Nat) (hq : 0<sumMass xs q)
    (hp : 0<sumMass xs p) (hm : ∀ i, i∈xs → 0<m i) :
    (panel xs q p m).equalValue (cost xs q p) ↔
      ∀ i, i∈xs → q i * sumMass xs (tilt p m) = tilt p m i * sumMass xs q := by
  unfold Ratio.equalValue
  rw [(cross_products xs q p m).1,(cross_products xs q p m).2]
  have eq := RationalGibbs.cost_eq_one_iff xs q _ hq (Nat.lt_of_lt_of_le hp (tilt_grows xs p m hm))
  constructor
  · intro e
    exact eq.mp (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) e)
  · exact fun h => congrArg (_ * ·) (eq.mpr h)

/-- Multiplying all panel numerators by c multiplies both raw ratio
coordinates by c^Q. This accounts for clearing common rational denominators. -/
theorem common_scale (xs : List X) (q p m : X → Nat) (c : Nat) :
    panel xs q p (fun i => c*m i) = (panel xs q p m).inflate (c^(sumMass xs q)) := by
  have z := (sum_congr xs (tilt p (fun i => c*m i)) (fun i => c*tilt p m i)
    (fun i _ => leftComm _ _ _)).trans (mass_rescale xs (tilt p m) c)
  dsimp only [panel,Ratio.inflate]
  rw [product_rescale,z,product_power,mul_assoc]

/-- The product of all reference cell counts is a concrete common scale. -/
def baseProduct (p : X → Nat) : List X → Nat
  | [] => 1
  | i :: xs => p i * baseProduct p xs

/-- Remove the first factor equal to the requested count. Repeated cells
and repeated counts need no equality operation on labels. -/
def cofactor (p : X → Nat) (i : X) : List X → Nat
  | [] => 1
  | j :: xs => if p i = p j then baseProduct p xs else p j * cofactor p i xs

theorem cofactor_spec (xs : List X) (p : X → Nat) (i : X) (hi : i∈xs) :
    p i * cofactor p i xs = baseProduct p xs := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    change p i * (if p i=p j then baseProduct p xs else p j*cofactor p i xs) =
      p j*baseProduct p xs
    cases Nat.decEq (p i) (p j) with
    | isTrue eq => rw [ite_eq_left eq,eq]
    | isFalse ne =>
      rw [ite_eq_right ne,leftComm,ih (by cases hi with
        | head => exact False.elim (ne rfl)
        | tail _ h => exact h)]

private theorem base_positive (xs : List X) (p : X → Nat) (pos : ∀ i, i∈xs → 0<p i) :
    0<baseProduct p xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons i xs ih => exact Nat.mul_pos (pos i (.head _)) (ih (fun k hk => pos k (.tail _ hk)))

def attaining (xs : List X) (q p : X → Nat) (i : X) := q i * cofactor p i xs

theorem tilts_to_source (xs : List X) (q p : X → Nat) (i : X) (hi : i∈xs) :
    tilt p (attaining xs q p) i = baseProduct p xs * q i := by
  unfold tilt attaining
  rw [leftComm,cofactor_spec xs p i hi,Nat.mul_comm]

theorem attaining_positive (xs : List X) (q p : X → Nat) (pq : ∀ i, i∈xs → 0<q i)
    (pp : ∀ i, i∈xs → 0<p i) : ∀ i, i∈xs → 0<attaining xs q p i := by
  intro i hi
  apply Nat.mul_pos (pq i hi)
  cases h : cofactor p i xs with
  | zero =>
    have contra := cofactor_spec xs p i hi
    rw [h,Nat.mul_zero] at contra
    exact False.elim (Nat.lt_irrefl 0 (contra.symm ▸ base_positive xs p pp))
  | succ n => exact Nat.zero_lt_succ n

theorem attained (xs : List X) (q p : X → Nat) (hq : 0<sumMass xs q) (hp : 0<sumMass xs p)
    (pq : ∀ i, i∈xs → 0<q i) (pp : ∀ i, i∈xs → 0<p i) :
    (panel xs q p (attaining xs q p)).equalValue (cost xs q p) := by
  apply (equality_iff xs q p _ hq hp (attaining_positive xs q p pq pp)).mpr
  have z := (sum_congr xs _ _ (tilts_to_source xs q p)).trans (mass_rescale xs q (baseProduct p xs))
  intro i hi
  rw [z,tilts_to_source xs q p i hi,leftComm,mul_assoc]

/-- Division-free strict logarithmic threshold for an arbitrary positive
ratio, even when its logarithm is negative. The input test m/n is nonnegative. -/
def strict (r : Ratio) (Q m n : Nat) : Prop :=
  r.denominator^n * 2^(m*Q) < r.numerator^n

private theorem strict_mono {x y : Ratio} (order : x.below y) (fy : y.finite) {Q m n : Nat}
    (hit : strict x Q m n) : strict y Q m n := by
  have powBound := Nat.pow_le_pow_left order n
  rw [product_power,product_power] at powBound
  have gap : (y.denominator^n*2^(m*Q))*x.denominator^n < y.numerator^n*x.denominator^n := calc
    (y.denominator^n*2^(m*Q))*x.denominator^n =
      (x.denominator^n*2^(m*Q))*y.denominator^n := by
        conv => lhs; simp only [mul_assoc,Nat.mul_comm,leftComm]
        all_goals conv => rhs; simp only [mul_assoc,Nat.mul_comm,leftComm]
    _ < x.numerator^n*y.denominator^n := Nat.mul_lt_mul_of_pos_right hit (Nat.pow_pos fy)
    _ ≤ y.numerator^n*x.denominator^n := powBound
  exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_right _ bad) gap

theorem dual_lower (xs : List X) (q p m : X → Nat) (hq : 0<sumMass xs q)
    (hp : 0<sumMass xs p) (finite : (cost xs q p).finite) (hm : ∀ i, i∈xs → 0<m i)
    (k n : Nat) (hit : strict (panel xs q p m) (sumMass xs q) k n) :
    LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp finite) k n :=
  (LogOrder.bracket_cut_iff (RationalKL.reciprocal xs q p hq hp finite) _ hq k n).mpr
    (strict_mono (dual_bound xs q p m hq hp hm) finite hit)

/-- Exact dual presentation of all inherited strict bit thresholds. Its
maximizing integer panel is exhibited by attaining. -/
theorem finiteValue_iff_panel (xs : List X) (q p : X → Nat) (hq : 0<sumMass xs q)
    (hp : 0<sumMass xs p) (pq : ∀ i, i∈xs → 0<q i) (pp : ∀ i, i∈xs → 0<p i) (k n : Nat) :
    let f := (cost_finite_iff xs q p hq).mpr (fun i hi _ => pp i hi)
    LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp f) k n ↔
      ∃ m, (∀ i, i∈xs → 0<m i) ∧ strict (panel xs q p m) (sumMass xs q) k n := by
  intro f
  constructor
  · intro hit
    let m := attaining xs q p
    have hm := attaining_positive xs q p pq pp
    have eq := attained xs q p hq hp pq pp
    have ord : (cost xs q p).below (panel xs q p m) := Nat.le_of_eq eq.symm
    have fin : (panel xs q p m).finite := Nat.pow_pos (Nat.lt_of_lt_of_le hp (tilt_grows xs p m hm))
    exact ⟨m,hm,strict_mono ord fin
      ((LogOrder.bracket_cut_iff (RationalKL.reciprocal xs q p hq hp f) _ hq k n).mp hit)⟩
  · rintro ⟨m,hm,hit⟩
    exact dual_lower xs q p m hq hp f hm k n hit

end Edition.RationalDual
#print axioms Edition.RationalDual.dual_bound
#print axioms Edition.RationalDual.equality_iff
#print axioms Edition.RationalDual.common_scale
#print axioms Edition.RationalDual.attained
#print axioms Edition.RationalDual.dual_lower
#print axioms Edition.RationalDual.finiteValue_iff_panel
