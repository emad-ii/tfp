import PositiveLog
set_option genInjectivity false
namespace PositiveLog
open Edition.Arithmetic (mul_assoc)

theorem powers_strict_iff (a b k : Nat) (hk : 0<k) : a^k<b^k ↔ a<b :=
  ⟨fun hit => Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.pow_le_pow_left bad k) hit,
    fun hit => powerStrict hit hk⟩

/-- Rescaling the signed probe and its denominator gives the same reading. -/
theorem rescale (r : Ratio) (u v n k : Nat) (hn : 0<n) (hk : 0<k) :
    lower r (u*k) (v*k) (n*k) ↔ lower r u v n :=
  (signed_power_cut r _ _ _ (Nat.mul_pos hn hk)).trans (by
    rw [powerMul,powerMul,powerMul,powerMul,←productPower,←productPower]
    exact (powers_strict_iff _ _ _ hk).trans (signed_power_cut r _ _ _ hn).symm)

/-- The two signed-numerator representatives u−v and (t+u)−(t+v)
have identical lower tests. -/
theorem cancel_shift (r : Ratio) (u v n t : Nat) (hn : 0<n) :
    lower r (t+u) (t+v) n ↔ lower r u v n := by
  apply (signed_power_cut r _ _ _ hn).trans
  rw [powerAdd,powerAdd,Nat.mul_comm (2^t) (2^u),Nat.mul_comm (2^t) (2^v),
    shuffle (2^u),shuffle (2^v)]
  exact (cancelStrictRight (Nat.pow_pos (by decide : 0<2))).trans (signed_power_cut r _ _ _ hn).symm

private theorem transportPower (x y : Ratio) (eq : x.num*y.den=y.num*x.den) (u v n : Nat)
    (hit : 2^u*x.den^n < 2^v*x.num^n) : 2^u*y.den^n < 2^v*y.num^n := by
  have factors := congrArg (fun a : Nat => a^n) eq
  change (x.num*y.den)^n=(y.num*x.den)^n at factors
  rw [productPower,productPower] at factors
  apply (cancelStrictRight (Nat.pow_pos x.den_pos)).mp
  rw [shuffle (2^u),mul_assoc (2^v),←factors,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hit (Nat.pow_pos y.den_pos)

/-- This is a readout of the rational number, independent of which pair
of positive integers presents it. -/
theorem same_ratio (x y : Ratio) (eq : x.num*y.den=y.num*x.den) (u v n : Nat) (hn : 0<n) :
    lower x u v n ↔ lower y u v n := (signed_power_cut x _ _ _ hn).trans
      ((Iff.intro (transportPower x y eq u v n) (transportPower y x eq.symm u v n)).trans
        (signed_power_cut y _ _ _ hn).symm)

theorem left_lives (r : Ratio) (n : Nat) : lower r (digit r n) (offset r n) n :=
  Nat.le_of_eq (Nat.add_comm _ _)

private theorem cancelLe {a b c : Nat} (h : a+c≤b+c) : a≤b :=
  Nat.le_of_not_gt fun fail => Nat.not_lt_of_ge h (Nat.add_lt_add_right fail c)

theorem right_excluded (r : Ratio) (n : Nat) : ¬lower r (digit r n+1) (offset r n) n := by
  intro bad
  change (digit r n+1)+offset r n ≤ offset r n+digit r n at bad
  rw [Nat.add_comm (offset r n) (digit r n)] at bad
  exact Nat.not_succ_le_self _ (cancelLe bad)

/-- The signed brackets actually nest under every common refinement.
The lower endpoints differ by fewer than k ticks of the refined grid,
and the signed offsets scale exactly. In particular, n=2^j gives a
regular nested signed name of width 2^(-j). -/
theorem refine_grid (r : Ratio) (n k : Nat) (hn : 0<n) (hk : 0<k) :
    digit r n*k ≤ digit r (n*k) ∧ digit r (n*k)<(digit r n+1)*k := by
  have low := (rescale r (digit r n) (offset r n) n k hn hk).mpr (left_lives r n)
  have high := fun h => right_excluded r n ((rescale r (digit r n+1) (offset r n) n k hn hk).mp h)
  have eq : offset r (n*k) = offset r n*k := (mul_assoc _ _ _).symm
  change digit r n*k+offset r (n*k)≤offset r n*k+digit r (n*k) at low
  rw [eq,Nat.add_comm (offset r n*k)] at low
  refine ⟨cancelLe low,Nat.lt_of_not_ge fun bad => high ?_⟩
  change (digit r n+1)*k+offset r (n*k)≤offset r n*k+digit r (n*k)
  rw [eq,Nat.add_comm (offset r n*k)]
  exact Nat.add_le_add_right bad _

/-- Example on each side of zero; strict equality at an exact dyadic
power is correctly excluded. -/
theorem examples :
    lower ⟨3,2,by decide,by decide⟩ 1 0 2 ∧
    ¬lower ⟨3,2,by decide,by decide⟩ 2 0 3 ∧
    lower ⟨2,3,by decide,by decide⟩ 0 2 3 ∧
    ¬lower ⟨2,3,by decide,by decide⟩ 0 1 2 ∧
    ¬lower ⟨1,2,by decide,by decide⟩ 0 1 1 := by unfold lower; decide

end PositiveLog
#print axioms PositiveLog.rescale
#print axioms PositiveLog.cancel_shift
#print axioms PositiveLog.same_ratio
#print axioms PositiveLog.left_lives
#print axioms PositiveLog.right_excluded
#print axioms PositiveLog.refine_grid
#print axioms PositiveLog.examples
