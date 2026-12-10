import Edition.PointScore

namespace Edition.LogBracket
open Edition.PointScore

/-- Smallest number of doublings that takes a up to b, bounded by fuel. -/
def steps (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if b ≤ a then 0 else (steps (a*2) b n)+1

private theorem double_power (a k : Nat) : a*2^(k+1) = (a*2)*2^k := by
  change a*(2^k*2) = (a*2)*2^k
  rw [Nat.mul_comm (2^k) 2, Edition.Arithmetic.mul_assoc]

theorem steps_spec (a b n : Nat) (enough : b ≤ a*2^n) :
    b ≤ a*2^(steps a b n) ∧
      ∀ k, steps a b n = k+1 → a*2^k < b := by
  induction n generalizing a with
  | zero =>
    exact ⟨enough, fun _ h => Nat.noConfusion h⟩
  | succ n ih =>
    by_cases hb : b ≤ a
    · have hit : steps a b (n+1) = 0 := ite_eq_left hb
      rw [hit]
      exact ⟨(Nat.mul_one a).symm ▸ hb, fun _ h => Nat.noConfusion h⟩
    · have miss : steps a b (n+1) = (steps (a*2) b n)+1 := ite_eq_right hb
      have ⟨upper, lower⟩ := ih (a*2) ((double_power a n) ▸ enough)
      rw [miss, double_power]
      refine ⟨upper, fun k e => ?_⟩
      cases k with
      | zero =>
        rw [Nat.pow_zero,Nat.mul_one]
        exact Nat.lt_of_not_ge hb
      | succ j =>
        rw [double_power]
        exact lower j (Nat.succ.inj e)

private theorem le_two_power (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have p : 0 < 2^n := Nat.pow_pos (by decide)
    have h := Nat.add_le_add ih p
    change n + 1 ≤ 2^n * 2
    rw [Nat.mul_succ,Nat.mul_one]
    exact h

/-- For a requested denominator n>0 this is the upper numerator of an
interval of width at most 1/n in base-two logarithmic units. -/
def upper (x : Mass) (n : Nat) := steps (x.num^n) (x.den^n) (x.den^n)

theorem upper_spec (x : Mass) (n : Nat) :
    x.den^n ≤ x.num^n * 2^(upper x n) ∧
      ∀ k, upper x n = k+1 → x.num^n * 2^k < x.den^n := by
  apply steps_spec
  apply Nat.le_trans (le_two_power _)
  have h := Nat.mul_le_mul_right (2^(x.den^n)) (show 1 ≤ x.num^n from Nat.pow_pos x.positive)
  rw [Nat.one_mul] at h
  exact h

/-- Every normalized point-score readout lies in the computed bracket.
The upper comparison uses negated strict order, so no omniscience on scores
or executable comparison of reals is required. -/
theorem brackets_score {G : Type} {K : Grade G} (r : Readout K) (x : Mass) (n : Nat) :
    (¬ K.lt (K.times (r.score Mass.half) (upper x n)) (K.times (r.score x) n)) ∧
    ∀ k, upper x n = k+1 → K.lt (K.times (r.score Mass.half) k) (K.times (r.score x) n) :=
  ⟨fun h => Nat.not_lt_of_ge (upper_spec x n).1 ((normalized_log_cut r x _ n).mp h),
   fun k h => (normalized_log_cut r x k n).mpr ((upper_spec x n).2 k h)⟩

/-- 2/3 is outside the binary point-mass lattice. Its unclipped score bracket
in units of 1/16 is (9,10], decided entirely by integer comparisons. -/
theorem two_thirds_sixteenths :
    upper (⟨2,3,by decide,by decide⟩ : Mass) 16 = 10 := by decide

end Edition.LogBracket
#print axioms Edition.LogBracket.steps_spec
#print axioms Edition.LogBracket.upper_spec
#print axioms Edition.LogBracket.brackets_score
#print axioms Edition.LogBracket.two_thirds_sixteenths
