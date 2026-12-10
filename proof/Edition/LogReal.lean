import Edition.LogBracket
namespace Edition.LogReal

open Edition.PointScore Edition.LogBracket Edition.Arithmetic
private theorem power_add (a m n : Nat) : a^(m+n) = a^m*a^n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih => exact (congrArg (· * a) ih).trans (mul_assoc _ _ _)

private theorem square_product (a b : Nat) : (a*a)*(b*b) = (a*b)*(a*b) := by
  calc
    (a*a)*(b*b) = a*(a*(b*b)) := mul_assoc _ _ _
    _ = a*((a*b)*b) := congrArg (a*·) (mul_assoc a b b).symm
    _ = a*((b*a)*b) := congrArg (fun t => a*(t*b)) (Nat.mul_comm a b)
    _ = a*(b*(a*b)) := congrArg (a*·) (mul_assoc b a b)
    _ = (a*b)*(a*b) := (mul_assoc a b (a*b)).symm

private theorem doubled (x : Mass) (n j : Nat) :
    x.num^(n+n)*2^(j+j) = (x.num^n*2^j)*(x.num^n*2^j) := by
  rw [power_add, power_add, square_product]

theorem index_lt_upper (x : Mass) (n k : Nat)
    (lt : x.num^n * 2^k < x.den^n) : k < upper x n := by
  apply Nat.lt_of_not_ge
  intro no
  have order := Nat.mul_le_mul_left (x.num^n) (Nat.pow_le_pow_right (by decide : 0<2) no)
  exact Nat.not_lt_of_ge (Nat.le_trans (upper_spec x n).1 order) lt

theorem upper_minimal (x : Mass) (n k : Nat)
    (hi : x.den^n ≤ x.num^n * 2^k) : upper x n ≤ k := by
  cases hu : upper x n with
  | zero => exact Nat.zero_le _
  | succ j =>
    have lo := (upper_spec x n).2 j hu
    apply Nat.lt_of_not_ge
    intro bad
    exact (Nat.not_lt_of_ge (Nat.le_trans hi (Nat.mul_le_mul_left (x.num^n)
      (Nat.pow_le_pow_right (by decide : 0<2) bad)))) lo

/-- Recomputing the bracket at twice the precision gives a nested interval.
Both inequalities are in numerator units at the finer precision. -/
theorem refine_bracket (x : Mass) (n : Nat) :
    upper x (n+n) ≤ upper x n + upper x n ∧
      upper x n + upper x n ≤ upper x (n+n) + 1 := by
  constructor
  · apply upper_minimal
    rw [doubled, power_add]
    exact Nat.mul_self_le_mul_self (upper_spec x n).1
  · cases hu : upper x n with
    | zero => exact Nat.zero_le _
    | succ j =>
      have lo := (upper_spec x n).2 j hu
      have sq : x.num^(n+n) * 2^(j+j) < x.den^(n+n) := by
        rw [doubled, power_add]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt lo))
          (Nat.mul_lt_mul_of_pos_left lo (Nat.pow_pos (Nat.lt_of_lt_of_le x.positive x.bounded)))
      have h := Nat.succ_le_succ (index_lt_upper x (n+n) (j+j) sq)
      rw [Nat.succ_add,Nat.add_succ]
      exact h

/-- A real presentation by nested dyadic brackets [(uₖ−1)/2^k, uₖ/2^k].
The lower endpoint here is a mathematical signed rational when uₖ=0. -/
structure BinaryBracket where
  numerator : Nat → Nat
  nested : ∀ k, numerator (k+1) ≤ numerator k + numerator k ∧
    numerator k + numerator k ≤ numerator (k+1) + 1

private theorem double_pow_two (k : Nat) : 2^(k+1) = 2^k + 2^k :=
  congrArg (· + 2^k) (Nat.mul_one (2^k))

/-- A concrete constructive real for minus the base-two logarithm of each
positive rational unit mass. Each digit is computed by bounded integer search. -/
def minusLogTwo (x : Mass) : BinaryBracket where
  numerator k := upper x (2^k)
  nested k := (double_pow_two k).symm ▸ refine_bracket x (2^k)

theorem represents_score {G : Type} {K : Grade G} (r : Readout K) (x : Mass) (k : Nat) :
    (¬ K.lt (K.times (r.score Mass.half) ((minusLogTwo x).numerator k))
      (K.times (r.score x) (2^k))) ∧
    ∀ j, (minusLogTwo x).numerator k = j+1 →
      K.lt (K.times (r.score Mass.half) j) (K.times (r.score x) (2^k)) :=
  brackets_score r x (2^k)
end Edition.LogReal
#print axioms Edition.LogReal.refine_bracket
#print axioms Edition.LogReal.minusLogTwo
#print axioms Edition.LogReal.represents_score
