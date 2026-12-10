import Edition.NatArithmetic

namespace Edition.LogSeparation

open Edition.Arithmetic (mul_assoc)

private theorem swap_factors (x y z : Nat) : (x * y) * z = (x * z) * y :=
  (mul_assoc x y z).trans
    ((congrArg (x * ·) (Nat.mul_comm y z)).trans (mul_assoc x z y).symm)

/-- The first two terms of the binomial bound, with no division. -/
theorem bernoulli_bound {a b : Nat} (hba : b < a) (n : Nat) :
    (b + n) * b ^ n ≤ b * a ^ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have coeff : ((b + n) + 1) * b ≤ (b + n) * a := calc
      ((b + n) + 1) * b = (b + n) * b + b := Nat.succ_mul _ _
      _ ≤ (b + n) * b + (b + n) := Nat.add_le_add_left (Nat.le_add_right b n) _
      _ = (b + n) * (b + 1) := rfl
      _ ≤ (b + n) * a := Nat.mul_le_mul_left _ hba
    calc
      (b + (n + 1)) * b ^ (n + 1) = (((b + n) + 1) * b) * b ^ n :=
        ((mul_assoc ((b + n) + 1) (b ^ n) b).symm).trans (swap_factors _ _ _)
      _ ≤ ((b + n) * a) * b ^ n := Nat.mul_le_mul_right _ coeff
      _ = ((b + n) * b ^ n) * a := swap_factors _ _ _
      _ ≤ (b * a ^ n) * a := Nat.mul_le_mul_right _ ih
      _ = b * a ^ (n + 1) := mul_assoc _ _ _

/-- The integer comparison that separates a strict rational ratio from one
at the explicit dyadic precision index `b`. -/
theorem strict_power_gap {a b : Nat} (hb : 0 < b) (hba : b < a) :
    b ^ (2 ^ b) * 2 < a ^ (2 ^ b) := by
  let n := 2 ^ b
  have hn : b < n := Nat.lt_two_pow_self
  have cross : b * (b ^ n * 2) < b * a ^ n := calc
    b * (b ^ n * 2) = b * (2 * b ^ n) := congrArg (b * ·) (Nat.mul_comm _ _)
    _ = (b * 2) * b ^ n := (mul_assoc _ _ _).symm
    _ = (b + b) * b ^ n := congrArg (· * b ^ n) (congrArg (· + b) (Nat.mul_one b))
    _ < (b + n) * b ^ n := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hn b)
      (Nat.pow_pos hb)
    _ ≤ b * a ^ n := bernoulli_bound hba n
  exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_left b bad) cross

#print axioms swap_factors
#print axioms bernoulli_bound
#print axioms strict_power_gap

end Edition.LogSeparation
