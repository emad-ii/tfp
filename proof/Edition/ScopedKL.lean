import Edition.RealLogReport

set_option genInjectivity false

namespace Edition.ScopedKL
open Edition.FiniteRealChain
open Edition.RealFlag (Complement FiniteOrder)
open Edition.RealAccountingCapstone (Alignment Faithful tightCases)
open Edition.Cauchy (Scalar)
open Edition.RealLogReport

variable {K : Type} (A : MassAlgebra K) (R : Scalar K) (C : Complement A)

private theorem sum_scale {X : Type} (l : List X) (f : X → K) (k : K) :
    sum A l (fun i => A.mul k (f i)) = A.mul k (sum A l f) := by
  induction l with
  | nil => exact (A.mul_zero _).symm
  | cons x xs ih =>
    change A.add (A.mul k (f x)) (sum A xs (fun i => A.mul k (f i))) =
      A.mul k (A.add (f x) (sum A xs f))
    rw [ih, A.mul_add]

/-- On the same supported finite record, the calibrated logarithmic
carrier and exact final-state accounting determine one cost up to
positive scale. The scales are fixed globally by one common point
experiment. This form uses no quotient, division of costs, choice of
support, or preselected value for the log at zero. -/
theorem unique_up_to_scale
    (M : Alignment A R C) (E : LogData A R) (O : FiniteOrder A)
    (D₁ D₂ : Accounting A) (faith₁ : Faithful A D₁) (faith₂ : Faithful A D₂)
    (cancel : ∀ {a b c}, A.add a c = A.add b c → a = b)
    (sub : K → K → K) (subAdd : ∀ a b, A.add (sub a b) b = a)
    (mulAssoc : ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z)) :
    ∃ k₁ k₂, A.pos k₁ ∧ A.pos k₂ ∧
      ∀ {X : Type} [DecidableEq X] (F : Atoms A X) {q p : X → K},
        Valid A F.list q → Valid A F.list p → Dom A q p →
        A.mul k₂ (D₁.cost q p) = A.mul k₁ (D₂.cost q p) := by
  let k₁ := calibrationScale A R C E D₁
  let k₂ := calibrationScale A R C E D₂
  refine ⟨k₁, k₂, (pointLogInterior A R C M E D₁ faith₁).1,
    (pointLogInterior A R C M E D₂ faith₂).1, ?_⟩
  intro X inst F q p hq hp hdom
  obtain ⟨_, f₁, h₁, hsum₁⟩ := supportedReport A R C M E O F D₁ faith₁ hq hp hdom
    (fun h => cancel h) sub subAdd mulAssoc
  obtain ⟨_, f₂, h₂, hsum₂⟩ := supportedReport A R C M E O F D₂ faith₂ hq hp hdom
    (fun h => cancel h) sub subAdd mulAssoc
  rw [hsum₁, hsum₂, ← sum_scale A F.list f₁, ← sum_scale A F.list f₂]
  apply sum_congr
  intro i _
  apply tightCases R (P := A.pos (q i))
  · intro h
    rw [(h₁ i).1 h, (h₂ i).1 h]
    let z := A.mul (q i) (sub (E.nlog (p i) ((M.pos_iff _).mp (hdom i h)))
      (E.nlog (q i) ((M.pos_iff _).mp h)))
    change A.mul k₂ (A.mul k₁ z) = A.mul k₁ (A.mul k₂ z)
    exact (mulAssoc k₂ k₁ z).symm.trans
      ((congrArg (fun k => A.mul k z) (A.mul_comm k₂ k₁)).trans (mulAssoc k₁ k₂ z))
  · intro h
    rw [(h₁ i).2 h, (h₂ i).2 h, A.mul_zero, A.mul_zero]

/-- A retained finite support mask gives one explicit native KL sum.
The mask is not a selector for costs, and its validity is stated. -/
theorem native_kl_formula
    (M : Alignment A R C) (E : LogData A R) (O : FiniteOrder A)
    (D : Accounting A) (faith : Faithful A D)
    (cancel : ∀ {a b c}, A.add a c = A.add b c → a = b)
    (sub : K → K → K) (subAdd : ∀ a b, A.add (sub a b) b = a)
    (mulAssoc : ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z))
    {X : Type} [DecidableEq X] (F : Atoms A X) {q p : X → K}
    (hq : Valid A F.list q) (hp : Valid A F.list p) (hdom : Dom A q p)
    (mark : X → Bool) (correct : ∀ i, mark i = true ↔ A.pos (q i)) :
    let k := calibrationScale A R C E D
    let cell (i : X) := if h : mark i = true then
      let pos := (correct i).mp h
      A.mul (q i) (sub (E.nlog (p i) ((M.pos_iff _).mp (hdom i pos)))
        (E.nlog (q i) ((M.pos_iff _).mp pos)))
      else A.zero
    A.pos k ∧ D.cost q p = A.mul k (sum A F.list cell) := by
  dsimp only
  obtain ⟨pos, f, hcell, hc⟩ := supportedReport A R C M E O F D faith hq hp hdom
    (fun h => cancel h) sub subAdd mulAssoc
  refine ⟨pos, ?_⟩
  rw [hc, ← sum_scale]
  apply sum_congr
  intro i _
  by_cases h : mark i = true
  · rw [dite_eq_left h]
    exact (hcell i).1 ((correct i).mp h)
  · rw [dite_eq_right h, A.mul_zero]
    exact (hcell i).2 (fun hpos => h ((correct i).mpr hpos))

#print axioms native_kl_formula
#print axioms unique_up_to_scale
end Edition.ScopedKL
