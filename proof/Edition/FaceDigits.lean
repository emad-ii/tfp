import Edition.InteriorKL

set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.FaceDigits
open Optimization PointScore
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

private theorem lc (x y z : Nat) : x*(y*z)=y*(x*z) := by
  rw [←mul_assoc,Nat.mul_comm x y,mul_assoc]

private theorem pc (a n k : Nat) : (a^n)^k = a^(n*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]

/-- The dyadic integer d is an upper log reading with error bounded by s. -/
structure Band (a : Ratio) (d s : Nat) : Prop where
  lower : a.numerator ≤ a.denominator*2^d
  upper : a.denominator*2^d ≤ a.numerator*2^s

theorem actual (xs : List X) (q p : X → Nat) (hq hp hf) (k : Nat) :
    Band ((cost xs q p).power (2^k))
      (InteriorKL.upperNum (RationalKL.finiteValue xs q p hq hp hf) k) 1 := by
  let x := RationalKL.reciprocal xs q p hq hp hf
  let n := 2^k
  let j := LogBracket.upper x n
  have h := LogBracket.upper_spec x n
  constructor
  · exact h.1
  · change x.num^n*2^j ≤ x.den^n*2^1
    cases e : j with
    | zero =>
      change x.num^n*1 ≤ x.den^n*2
      rw [Nat.mul_one]
      exact Nat.le_trans (Nat.pow_le_pow_left x.bounded n) (Nat.le_mul_of_pos_right _ (by decide))
    | succ i =>
      have prev := h.2 i e
      rw [Nat.pow_succ,←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt prev)

theorem product {a b : Ratio} {i j s t : Nat} (u : Band a i s) (v : Band b j t) :
    Band (a.times b) (i+j) (s+t) := by
  constructor
  · change a.numerator*b.numerator ≤ (a.denominator*b.denominator)*2^(i+j)
    rw [power_add,shuffle a.denominator]
    exact Nat.mul_le_mul u.lower v.lower
  · change (a.denominator*b.denominator)*2^(i+j) ≤ (a.numerator*b.numerator)*2^(s+t)
    rw [power_add,power_add,shuffle a.denominator,shuffle a.numerator]
    exact Nat.mul_le_mul u.upper v.upper

theorem power {a : Ratio} {i s : Nat} (u : Band a i s) (n : Nat) :
    Band (a.power n) (i*n) (s*n) := by
  constructor
  · change a.numerator^n ≤ a.denominator^n*2^(i*n)
    rw [←pc,←product_power]
    exact Nat.pow_le_pow_left u.lower n
  · change a.denominator^n*2^(i*n) ≤ a.numerator^n*2^(s*n)
    rw [←pc,←pc,←product_power,←product_power]
    exact Nat.pow_le_pow_left u.upper n

theorem dyadic (i : Nat) : Band ⟨2^i,1⟩ i 0 := by
  constructor
  · change 2^i ≤ 1*2^i
    rw [Nat.one_mul]
    exact Nat.le_refl _
  · change 1*2^i ≤ 2^i*1
    rw [Nat.one_mul,Nat.mul_one]
    exact Nat.le_refl _

theorem digit_le {a b : Ratio} {k l e f : Nat} (A : Band a k e) (B : Band b l f)
    (eq : a.equalValue b) (ad : a.finite) (bd : b.finite) : k ≤ l+e := by
  let z := a.denominator*b.denominator
  have zpos : 0<z := Nat.mul_pos ad bd
  have compare : (2^k)*z ≤ (2^(l+e))*z := calc
    (2^k)*z = (a.denominator*2^k)*b.denominator := by
      unfold z
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
    _ ≤ a.numerator*2^e*b.denominator := Nat.mul_le_mul_right _ A.upper
    _ = b.numerator*a.denominator*2^e := (by
      change a.numerator*b.denominator = b.numerator*a.denominator at eq
      rw [←eq]
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
      )
    _ ≤ (b.denominator*2^l)*a.denominator*2^e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ B.lower)
    _ = (2^(l+e))*z := by
      unfold z
      rw [power_add]
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
  have powers := Nat.le_of_mul_le_mul_right compare zpos
  apply Nat.le_of_not_lt
  intro reverse
  have pos := Nat.pow_pos (by decide : 0<2) (n := l+e)
  have step := Nat.mul_lt_mul_of_pos_left (by decide : 1<2) pos
  rw [Nat.mul_one] at step
  exact Nat.not_lt_of_ge powers (Nat.lt_of_lt_of_le step
    (Nat.pow_le_pow_right (by decide : 0<2) reverse))

theorem affine_digit_error (c one two : Ratio) (N T d d₁ d₂ : Nat)
    (hc : c.finite) (h₁ : one.finite) (h₂ : two.finite)
    (h : two.numerator^2 * (one.denominator * c.denominator^3) =
      2^(2*N) * (one.numerator * c.numerator^3) * two.denominator^2)
    (a : Band (c.power T) d 1) (b : Band (one.power T) d₁ 1) (e : Band (two.power T) d₂ 1) :
    d₁+d*3+2*N*T ≤ d₂*2+4 ∧ d₂*2 ≤ d₁+d*3+2*N*T+2 := by
  let L := (two.power T).power 2
  let R := ((one.power T).times ((c.power T).power 3)).times ⟨2^(2*N*T),1⟩
  have lr : L.equalValue R := by
    have he := congrArg (·^T) h
    change (two.numerator^T)^2*((one.denominator^T*(c.denominator^T)^3)*1) =
      ((one.numerator^T*(c.numerator^T)^3)*2^(2*N*T))*(two.denominator^T)^2
    calc
      _ = (two.numerator^2*(one.denominator*c.denominator^3))^T := by
        rw [Nat.mul_one]
        conv => lhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
        all_goals conv => rhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
      _ = _ := he
      _ = _ := by
        conv => lhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
        all_goals conv => rhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
  have lpos : L.finite := Nat.pow_pos (Nat.pow_pos h₂)
  have rpos : R.finite := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos h₁) (Nat.pow_pos (Nat.pow_pos hc))) Nat.zero_lt_one
  have lb := power e 2
  have rb := product (product b (power a 3)) (dyadic (2*N*T))
  have rev : R.equalValue L := lr.symm
  exact ⟨digit_le rb lb rev rpos lpos,digit_le lb rb lr lpos rpos⟩

end Edition.FaceDigits

#print axioms Edition.FaceDigits.actual
#print axioms Edition.FaceDigits.affine_digit_error
