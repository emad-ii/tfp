import Edition.Probability

set_option genInjectivity false

namespace Edition.Cauchy

open Edition.Probability (OrderedAddition multiple multiple_cancel)

universe u
variable {K : Type u}

/-- Unreduced positive numerator and denominator. The indices m,n name m+1,n+1. -/
def RationalMark (A : OrderedAddition K) (one q : K) : Prop :=
  ∃ m n : Nat, multiple A q (n+1) = multiple A one (m+1)

/-- Scalar properties used below. The density field concerns ordinary positive
rational points; it quantifies over no readout. Positive quotients are only
required to exist as propositions. -/
structure Scalar (K : Type u) extends OrderedAddition K where
  one : K
  mul : K → K → K
  le : K → K → Prop
  le_refl : ∀ x, le x x
  weak : ∀ {x y}, lt x y → le x y
  incompatible : ∀ {x y}, lt x y → ¬ le y x
  lt_le_trans : ∀ {x y z}, lt x y → le y z → lt x z
  add_mono : ∀ {w x y z}, le w x → le y z → le (add w y) (add x z)
  cancel_right_le : ∀ {w x y}, le (add w y) (add x y) → le w x
  one_pos : lt zero one
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_add : ∀ c x y, mul c (add x y) = add (mul c x) (mul c y)
  add_mul : ∀ c d x, mul (add c d) x = add (mul c x) (mul d x)
  mul_strict : ∀ {c x y}, lt zero c → lt x y → lt (mul c x) (mul c y)
  positive_quotient : ∀ {c v}, lt zero c → lt zero v → ∃ z, lt zero z ∧ mul c z = v
  between : ∀ {x y}, lt zero x → lt x y →
    ∃ q, lt x q ∧ lt q y ∧ RationalMark toOrderedAddition one q

variable (R : Scalar K)

def AdditiveOnPositive (f : K → K) : Prop :=
  ∀ x y, R.lt R.zero x → R.lt R.zero y → f (R.add x y) = R.add (f x) (f y)

def MonotoneOnPositive (f : K → K) : Prop :=
  ∀ {x y}, R.lt R.zero x → R.lt R.zero y → R.le x y → R.le (f x) (f y)

private theorem positive_sum {x y} (hx : R.lt R.zero x) (hy : R.lt R.zero y) :
    R.lt R.zero (R.add x y) := by
  have step := R.add_right y hx
  rw [R.zero_add] at step
  exact R.trans hy step

theorem positive_multiple {x} (hx : R.lt R.zero x) (n : Nat) :
    R.lt R.zero (multiple R.toOrderedAddition x (n+1)) := by
  induction n with
  | zero =>
    change R.lt R.zero (R.add R.zero x)
    rw [R.zero_add]
    exact hx
  | succ n ih => exact positive_sum R ih hx

theorem map_positive_multiple {f : K → K} (ha : AdditiveOnPositive R f)
    {x} (hx : R.lt R.zero x) (n : Nat) :
    f (multiple R.toOrderedAddition x (n+1)) = multiple R.toOrderedAddition (f x) (n+1) := by
  induction n with
  | zero => exact (congrArg f (R.zero_add x)).trans (R.zero_add _).symm
  | succ n ih =>
    exact (ha _ x (positive_multiple R hx n) hx).trans (congrArg (fun a => R.add a (f x)) ih)

/-- The value on every positive rational is forced by additivity alone. -/
theorem value_at_mark {f : K → K} (ha : AdditiveOnPositive R f) {q}
    (hq : R.lt R.zero q) (mark : RationalMark R.toOrderedAddition R.one q) :
    f q = R.mul (f R.one) q := by
  obtain ⟨m,n,relation⟩ := mark
  let g := R.mul (f R.one)
  have ga : AdditiveOnPositive R g := fun x y _ _ => R.mul_add _ x y
  apply multiple_cancel R.toOrderedAddition n
  calc
    multiple R.toOrderedAddition (f q) (n+1) = f _ := (map_positive_multiple R ha hq n).symm
    _ = f _ := congrArg f relation
    _ = multiple R.toOrderedAddition (f R.one) (m+1) := map_positive_multiple R ha R.one_pos m
    _ = multiple R.toOrderedAddition (g R.one) (m+1) :=
      congrArg (fun x => multiple R.toOrderedAddition x (m+1)) (R.mul_one _).symm
    _ = g _ := (map_positive_multiple R ga R.one_pos m).symm
    _ = g _ := congrArg g relation.symm
    _ = multiple R.toOrderedAddition (g q) (n+1) := map_positive_multiple R ga hq n

/-- Monotonicity forces every value on the open ray to be nonnegative, even
when values at zero are entirely unconstrained. -/
theorem nonnegative_value {f : K → K} (hm : MonotoneOnPositive R f)
    (ha : AdditiveOnPositive R f) {x} (hx : R.lt R.zero x) : R.le R.zero (f x) := by
  have step := R.add_right x hx
  rw [R.zero_add] at step
  have bound := hm hx (positive_sum R hx hx) (R.weak step)
  rw [ha x x hx hx] at bound
  apply R.cancel_right_le (y := f x)
  rw [R.zero_add]
  exact bound

/-- Lemma 9.4 on the entire open positive ray of the supplied scalar.
No regularity assumption on f or value at zero is used. -/
theorem monotone_cauchy_positive {f : K → K} (hm : MonotoneOnPositive R f)
    (ha : AdditiveOnPositive R f) {x : K} (hx : R.lt R.zero x) :
    f x = R.mul (f R.one) x := by
  let g (t : K) := R.add (f t) t
  let c := g R.one
  have pg {t} (ht : R.lt R.zero t) : R.lt R.zero (g t) := by
    have bound := R.add_mono (nonnegative_value R hm ha ht) (R.le_refl t)
    rw [R.zero_add] at bound
    exact R.lt_le_trans ht bound
  have pc : R.lt R.zero c := pg R.one_pos
  have gm : MonotoneOnPositive R g := fun hv hw le => R.add_mono (hm hv hw le) le
  have marked {q} (hq : R.lt R.zero q) (mark : RationalMark R.toOrderedAddition R.one q) :
      g q = R.mul c q := by
    change R.add (f q) q = R.mul (R.add (f R.one) R.one) q
    rw [R.add_mul, R.one_mul, value_at_mark R ha hq mark]
  obtain ⟨z,hz,ratio⟩ := R.positive_quotient pc (pg hx)
  have same : z = x := by
    apply R.tight
    · intro zx
      obtain ⟨q,zq,qx,rational⟩ := R.between hz zx
      have hq := R.trans hz zq
      have bound := gm hq hx (R.weak qx)
      rw [marked hq rational, ← ratio] at bound
      exact R.incompatible (R.mul_strict pc zq) bound
    · intro xz
      obtain ⟨q,xq,qz,rational⟩ := R.between hx xz
      have hq := R.trans hx xq
      have bound := gm hx hq (R.weak xq)
      rw [marked hq rational, ← ratio] at bound
      exact R.incompatible (R.mul_strict pc qz) bound
  have shifted : R.add (f x) x = R.add (R.mul (f R.one) x) x := calc
    R.add (f x) x = R.mul c z := ratio.symm
    _ = R.mul (R.add (f R.one) R.one) x := congrArg (R.mul c) same
    _ = R.add (R.mul (f R.one) x) x := (R.add_mul _ _ _).trans
      (congrArg (R.add _) (R.one_mul x))
  apply R.tight
  · intro h
    exact R.irrefl _ (shifted ▸ R.add_right x h)
  · intro h
    exact R.irrefl _ (shifted.symm ▸ R.add_right x h)

#print axioms RationalMark
#print axioms Scalar
#print axioms AdditiveOnPositive
#print axioms MonotoneOnPositive
#print axioms positive_sum
#print axioms positive_multiple
#print axioms map_positive_multiple
#print axioms value_at_mark
#print axioms nonnegative_value
#print axioms monotone_cauchy_positive

end Edition.Cauchy
