import Edition.NatArithmetic

set_option genInjectivity false
namespace PositiveLog
open Edition.Arithmetic (mul_assoc)

/-- Common-factor comparisons use certificates on natural powers. -/
theorem powerAdd (a u v : Nat) : a^(u+v)=a^u*a^v := by
  induction v with
  | zero => exact (Nat.mul_one _).symm
  | succ v ih => exact (congrArg (·*a) ih).trans (mul_assoc _ _ _)

theorem powerMul (a u v : Nat) : a^(u*v)=(a^u)^v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [Nat.mul_succ,powerAdd,ih]; rfl

theorem shuffle (a b c : Nat) : a*b*c=a*c*b :=
  (mul_assoc _ _ _).trans ((congrArg (a*·) (Nat.mul_comm b c)).trans (mul_assoc _ _ _).symm)

theorem productPower (a b k : Nat) : (a*b)^k=a^k*b^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (a*b)^k*(a*b)=a^k*a*(b^k*b)
    rw [ih,←mul_assoc,shuffle (a^k) (b^k) a,mul_assoc]

theorem addMul (a b k : Nat) : (a+b)*k=a*k+b*k := by
  rw [Nat.mul_comm (a+b) k,Nat.mul_add,Nat.mul_comm k a,Nat.mul_comm k b]

theorem powerStrict {a b : Nat} (h : a<b) {n : Nat} (hn : 0<n) : a^n<b^n := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt h) n))
      (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)))

theorem cancelStrictRight {a b c : Nat} (hc : 0<c) : a*c<b*c ↔ a<b :=
  ⟨fun h => Nat.lt_of_not_ge (fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_right _ bad) h),
  fun h => Nat.mul_lt_mul_of_pos_right h hc⟩

/-- Least search-tree depth whose power-of-two span covers the input.
The update only inspects natural numbers. -/
def depth : Nat → Nat
  | 0 => 0
  | n+1 => let k := depth n
           if n+1≤2^k then k else k+1

theorem depth_cover (n : Nat) : n≤2^(depth n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    unfold depth
    by_cases hit : n+1≤2^(depth n)
    · exact (ite_eq_left hit).symm ▸ hit
    · rw [ite_eq_right hit]
      exact Nat.le_trans (Nat.succ_le_succ ih) (by
        change 2^(depth n)+1≤2^(depth n)*2
        rw [Nat.mul_succ,Nat.mul_one]
        exact Nat.add_le_add_left (Nat.pow_pos (by decide : 0<2)) _)

/-- Bisect an interval of exponents [lo,lo+2^k]. Retain the last
strictly lower exponent. -/
def bisect (A B lo : Nat) : Nat → Nat
  | 0 => lo
  | k+1 => let mid := lo+2^k
           if B*2^mid < A then bisect A B mid k else bisect A B lo k

theorem bisect_spec (A B lo k : Nat) (low : B*2^lo<A) (high : A≤B*2^(lo+2^k)) :
    let j := bisect A B lo k
    B*2^j<A ∧ A≤B*2^(j+1) := by
  induction k generalizing lo with
  | zero => exact ⟨low,high⟩
  | succ k ih =>
    let m := lo+2^k
    change let j := (if B*2^m<A then bisect A B m k else bisect A B lo k)
           B*2^j<A ∧ A≤B*2^(j+1)
    by_cases hit : B*2^m<A
    · rw [ite_eq_left hit]
      apply ih m hit
      have e : m+2^k=lo+2^(k+1) := by
        dsimp only [m]
        rw [Nat.add_assoc,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
      exact e.symm ▸ high
    · rw [ite_eq_right hit]
      exact ih lo low (Nat.le_of_not_gt hit)

structure Ratio where
  num : Nat
  den : Nat
  num_pos : 0<num
  den_pos : 0<den

/-- At n>0 the signed interval is ((digit−offset)/n,(digit+1−offset)/n].
The offset moves the exponent search into the natural numbers. -/
def offset (r : Ratio) (n : Nat) := r.den*n
def head (r : Ratio) (n : Nat) := 2^(offset r n)*r.num^n
def digit (r : Ratio) (n : Nat) : Nat :=
  bisect (head r n) (r.den^n) 0 (depth ((r.den+r.num)*n))

theorem grid (r : Ratio) (n : Nat) (hn : 0<n) :
    r.den^n*2^(digit r n)<head r n ∧ head r n≤r.den^n*2^(digit r n+1) := by
  apply bisect_spec
  · rw [Nat.pow_zero,Nat.mul_one]
    have h := powerStrict (Nat.lt_two_pow_self (n:=r.den)) hn
    rw [←powerMul] at h
    exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (Nat.pow_pos r.num_pos))
  · let lim := (r.den+r.num)*n
    have A : head r n ≤ 2^lim := by
      unfold head offset
      have bound := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=r.num))) n
      rw [←powerMul] at bound
      have h := Nat.mul_le_mul_left (2^(r.den*n)) bound
      rw [←powerAdd,←addMul] at h
      exact h
    have b : 2^lim ≤ 2^(2^(depth lim)) := Nat.pow_le_pow_right (by decide) (depth_cover lim)
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_trans A b) (Nat.le_mul_of_pos_left _ (Nat.pow_pos r.den_pos))

/-- Test the signed rational (u−v)/n against this independently computed grid. -/
def lower (r : Ratio) (u v n : Nat) : Prop := u+offset r n ≤ v+digit r n

theorem signed_power_cut (r : Ratio) (u v n : Nat) (hn : 0<n) :
    lower r u v n ↔ 2^u*r.den^n < 2^v*r.num^n := by
  let d := digit r n
  let s := offset r n
  have g := grid r n hn
  have cmp : lower r u v n ↔ 2^(u+s)*r.den^n < 2^v*head r n := by
    constructor
    · intro h
      have a := Nat.mul_le_mul_right (r.den^n) (Nat.pow_le_pow_right (by decide : 0<2) h)
      have b := Nat.mul_lt_mul_of_pos_left g.1 (Nat.pow_pos (by decide : 0<2) (n:=v))
      rw [Nat.mul_comm (r.den^n) _,←mul_assoc,←powerAdd] at b
      exact Nat.lt_of_le_of_lt a b
    · intro h
      apply Nat.le_of_not_gt
      intro bad
      have bound := Nat.mul_le_mul_left (2^v) g.2
      rw [Nat.mul_comm (r.den^n) _,←mul_assoc,←powerAdd] at bound
      have ex : v+(d+1)≤u+s := bad
      have above := Nat.mul_le_mul_right (r.den^n) (Nat.pow_le_pow_right (by decide : 0<2) ex)
      exact Nat.not_lt_of_ge (Nat.le_trans bound above) h
  refine cmp.trans ?_
  rw [powerAdd,head,←mul_assoc,shuffle (2^u),shuffle (2^v)]
  exact cancelStrictRight (Nat.pow_pos (by decide : 0<2))

end PositiveLog
#print axioms PositiveLog.depth_cover
#print axioms PositiveLog.bisect_spec
#print axioms PositiveLog.grid
#print axioms PositiveLog.signed_power_cut
