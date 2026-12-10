import Edition.Cauchy
set_option genInjectivity false

namespace Edition.RealPointCost

open Edition.Cauchy
universe u
variable {K : Type u} (R : Scalar K)

def Pos (x : K) : Prop := R.lt R.zero x

/-- Strict positive displacements suffice. A weak comparison is never
decided when proving monotonicity. -/
theorem weakMonoOfPositiveShift
    (weakTest : ∀ {x y}, R.le x y ↔ ¬ R.lt y x)
    (shift : ∀ {x y}, R.lt x y → ∃ d, Pos R d ∧ R.add d x = y)
    {f : K → K} (ha : AdditiveOnPositive R f)
    (nonnegative : ∀ {x}, Pos R x → R.le R.zero (f x)) :
    MonotoneOnPositive R f := by
  intro x y hx _hY xy
  apply weakTest.mpr
  intro scoreReverse
  have notXY : ¬ R.lt x y := by
    intro strictXY
    obtain ⟨d,hd,dy⟩ := shift strictXY
    have e := (congrArg f dy).symm.trans (ha d x hd hx)
    have compare := R.add_mono (nonnegative hd) (R.le_refl (f x))
    rw [R.zero_add, ← e] at compare
    exact R.incompatible scoreReverse compare
  have eq : x = y := R.tight notXY (weakTest.mp xy)
  exact R.irrefl (f x) (eq ▸ scoreReverse)

/-- The real point cost is fixed by multiplicative point accounting and
faithfulness. Decay is the ordinary positive exponential coordinate;
its algebraic law and range belong to the scalar carrier. -/
theorem determinesPositiveLog
    (weakTest : ∀ {x y}, R.le x y ↔ ¬ R.lt y x)
    (shift : ∀ {x y}, R.lt x y → ∃ d, Pos R d ∧ R.add d x = y)
    (decay s : K → K)
    (decayPos : ∀ {t}, Pos R t → Pos R (decay t))
    (decayBelowOne : ∀ {t}, Pos R t → R.lt (decay t) R.one)
    (expAddition : ∀ {x y}, Pos R x → Pos R y →
        decay (R.add x y) = R.mul (decay x) (decay y))
    (account : ∀ {x y}, Pos R x → R.lt x R.one → Pos R y → R.lt y R.one →
        s (R.mul x y) = R.add (s x) (s y))
    (faithful : ∀ {x}, Pos R x → R.lt x R.one → Pos R (s x)) :
    Pos R (s (decay R.one)) ∧
      ∀ {t}, Pos R t → s (decay t) = R.mul (s (decay R.one)) t := by
  let f := fun t => s (decay t)
  have hpos {t} (ht : Pos R t) : Pos R (f t) :=
    faithful (decayPos ht) (decayBelowOne ht)
  have hadd : AdditiveOnPositive R f := by
    intro x y hx hy
    change s (decay (R.add x y)) = R.add (s (decay x)) (s (decay y))
    rw [expAddition hx hy]
    exact account (decayPos hx) (decayBelowOne hx) (decayPos hy) (decayBelowOne hy)
  have hmono : MonotoneOnPositive R f := weakMonoOfPositiveShift R weakTest shift hadd
    (fun h => R.weak (hpos h))
  exact ⟨hpos R.one_pos, fun ht => monotone_cauchy_positive R hmono hadd ht⟩

/-- An arbitrary nontrivial mass inherits the law via a represented
logarithmic coordinate. Neither an inverse function nor a chosen
witness is supplied. Certainty keeps the upstream self-cost. -/
theorem determinesAtMass
    (weakTest : ∀ {x y}, R.le x y ↔ ¬ R.lt y x)
    (shift : ∀ {x y}, R.lt x y → ∃ d, Pos R d ∧ R.add d x = y)
    (decay s : K → K)
    (decayPos : ∀ {t}, Pos R t → Pos R (decay t))
    (decayBelowOne : ∀ {t}, Pos R t → R.lt (decay t) R.one)
    (expAddition : ∀ {x y}, Pos R x → Pos R y →
        decay (R.add x y) = R.mul (decay x) (decay y))
    (account : ∀ {x y}, Pos R x → R.lt x R.one → Pos R y → R.lt y R.one →
        s (R.mul x y) = R.add (s x) (s y))
    (faithful : ∀ {x}, Pos R x → R.lt x R.one → Pos R (s x))
    (range : ∀ {x}, Pos R x → R.lt x R.one → ∃ t, Pos R t ∧ decay t = x)
    (x : K) (hx : Pos R x) (hBelow : R.lt x R.one) :
    ∃ t, Pos R t ∧ decay t = x ∧ s x = R.mul (s (decay R.one)) t := by
  obtain ⟨t,ht,e⟩ := range hx hBelow
  have law := (determinesPositiveLog R weakTest shift decay s decayPos decayBelowOne
    expAddition account faithful).2 ht
  exact ⟨t,ht,e,e ▸ law⟩

#print axioms weakMonoOfPositiveShift
#print axioms determinesPositiveLog
#print axioms determinesAtMass

end Edition.RealPointCost
