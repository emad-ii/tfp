import Edition.RealPointCost
import Edition.RealFlag

set_option genInjectivity false
namespace Edition.RealAccountingCapstone

open Edition.FiniteRealChain
open Edition.RealFlag
open Edition.RealPointCost
open Edition.Cauchy (Scalar)

variable {K : Type} (A : MassAlgebra K) (R : Scalar K) (C : Complement A)

/-- Reconcile two proof interfaces on the same scalar. These are identities
of scalar operations and a sign fact about the ordinary complement. -/
structure Alignment where
  add_eq : ∀ x y, A.add x y = R.add x y
  mul_eq : ∀ x y, A.mul x y = R.mul x y
  pos_iff : ∀ x, A.pos x ↔ Pos R x
  complementPos : ∀ {x}, R.lt x R.one → A.pos (C.comp x)

def Faithful (D : Accounting A) : Prop :=
  ∀ {X : Type} (xs : List X) {q p : X → K},
    Valid A xs q → Valid A xs p → Dom A q p →
    (∃ i, q i ≠ p i) → A.pos (D.cost q p)

theorem tightCases (R : Scalar K) {a b : K} {P : Prop}
    (yes : P → a = b) (no : (¬P) → a = b) : a = b := by
  apply R.tight
  · intro lt
    have n : ¬P := fun v => R.irrefl _ ((yes v) ▸ lt)
    exact R.irrefl _ ((no n) ▸ lt)
  · intro lt
    have n : ¬P := fun v => R.irrefl _ ((yes v).symm ▸ lt)
    exact R.irrefl _ ((no n).symm ▸ lt)

#print axioms tightCases
end Edition.RealAccountingCapstone
