import Init

namespace LocatedPositive

/-- Finite positive-total splitting requires only strict locatedness across
a positive interval, not a zero-or-positive decision on arbitrary reals. -/
theorem splitAdd {R : Type} [Zero R] [Add R] [LT R]
    (mid : ∀ {x : R}, 0 < x → ∃ d, 0 < d ∧ d < x)
    (located : ∀ {a b c : R}, a < b → a < c ∨ c < b)
    (trans : ∀ {a b c : R}, a < b → b < c → a < c)
    (addCancel : ∀ {a b : R}, a < a+b → 0 < b)
    {a b : R} (h : 0 < a+b) : 0 < a ∨ 0 < b := by
  obtain ⟨d, hd, hsmall⟩ := mid h
  exact (located (c := a) hd).elim Or.inl (fun ht => Or.inr (addCancel (trans ht hsmall)))

def total {X R : Type} [Zero R] [Add R] (xs : List X) (f : X → R) : R :=
  match xs with
  | [] => 0
  | a::ys => f a + total ys f

/-- Minimal strict-order facts needed to show that multiplying each mass
by its own positive finite factor preserves positive total mass. -/
theorem positiveTotal {X R : Type} [Zero R] [Add R] [Mul R] [LT R] [LE R]
    (split : ∀ {a b : R}, 0 < a+b → 0 < a ∨ 0 < b)
    (noZero : ¬ ((0:R) < 0))
    (posMul : ∀ {a b : R}, 0 < a → 0 < b → 0 < a*b)
    (zeroNonneg : (0 : R) ≤ 0)
    (nonnegOfPos : ∀ {x : R}, 0 < x → 0 ≤ x)
    (addNonneg : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ x+y)
    (mulNonneg : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ x*y)
    (sumLeftPositive : ∀ {x y : R}, 0 < x → 0 ≤ y → 0 < x+y)
    (sumRightPositive : ∀ {x y : R}, 0 ≤ x → 0 < y → 0 < x+y)
    (p m : X → R) (hp : ∀ x, 0 ≤ p x) (hm : ∀ x, 0 < m x) (xs : List X)
    (positive : 0 < total xs p) : 0 < total xs (fun i => p i * m i) := by
  have nonnegCell (a : X) : 0 ≤ p a * m a := mulNonneg (hp a) (nonnegOfPos (hm a))
  have nonnegTotal : ∀ ys, 0 ≤ total ys (fun i => p i * m i) := by
    intro ys
    induction ys with
    | nil => exact zeroNonneg
    | cons a ys ih => exact addNonneg (nonnegCell a) ih
  induction xs with
  | nil => exact (noZero positive).elim
  | cons a as ih =>
    rcases split positive with first | rest
    · exact sumLeftPositive (posMul first (hm a)) (nonnegTotal as)
    · exact sumRightPositive (nonnegCell a) (ih rest)

end LocatedPositive
#print axioms LocatedPositive.splitAdd
#print axioms LocatedPositive.positiveTotal
