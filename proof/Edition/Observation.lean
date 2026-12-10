import Init

namespace Edition.Observation
universe u v
/-- The record and the fresh point can be separated by a Boolean experiment. -/
def Separated {X : Type u} {n : Nat} (xs : Fin n → X) (z : X) : Prop :=
  ∃ test : X → Bool, test z = true ∧ ∀ i, test (xs i) = false

/-- The Boolean instance of the finite-record rival, using the constant false
continuation, is exactly this separation requirement. -/
theorem separated_iff_bool_rival {X : Type u} {n : Nat} (xs : Fin n → X) (z : X) :
    Separated xs z ↔ ∃ g : X → Bool, (∀ i, g (xs i) = false) ∧ g z ≠ false := by
  constructor
  · intro ⟨g, hg, rec⟩
    exact ⟨g, rec, fun h => Bool.noConfusion (hg.symm.trans h)⟩
  · intro ⟨g, rec, fresh⟩
    refine ⟨g, ?_, rec⟩
    cases e : g z with
    | false => exact (fresh e).elim
    | true => rfl

/-- Only equality to this one fresh point needs to be decidable. -/
theorem separated_of_point_decision {X : Type u} {n : Nat} (xs : Fin n → X) (z : X)
    (atZ : (x : X) → Decidable (x = z)) (fresh : ∀ i, z ≠ xs i) : Separated xs z := by
  let t := fun x => @decide (x = z) (atZ x)
  refine ⟨t, @decide_eq_true _ (atZ z) rfl, fun i => ?_⟩
  exact @decide_eq_false _ (atZ (xs i)) (fun h => fresh i h.symm)

theorem finite_record_two_continuations {X : Type u} {Y : Type v} {n : Nat}
    (xs : Fin n → X) (ys : Fin n → Y) (z : X) (sep : Separated xs z)
    (f : X → Y) (recorded : ∀ i, f (xs i) = ys i) (alternate : ∃ y, y ≠ f z) :
    ∃ g : X → Y, (∀ i, g (xs i) = ys i) ∧ g z ≠ f z := by
  obtain ⟨test, hit, miss⟩ := sep
  obtain ⟨y, hy⟩ := alternate
  refine ⟨fun x => if test x then y else f x, fun i => ?_, ?_⟩
  · change (if test (xs i) then y else f (xs i)) = ys i
    rw [miss i]
    exact recorded i
  · change (if test z then y else f z) ≠ f z
    rw [hit]
    exact hy

/-- The same normalized four-world model as the release, via integer
numerators. Probability and likelihood denominators are both 100.
Unnormalized posterior masses have denominator 10000. -/
theorem four_world_confirmation :
    let p₁ := 45; let p₂ := 5; let p₃ := 5; let p₄ := 45
    let l₁ := 5; let l₂ := 100; let l₃ := 1; let l₄ := 1
    let z := p₁*l₁ + p₂*l₂ + p₃*l₃ + p₄*l₄
    (0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ 0 ≤ p₄) ∧
    p₁+p₂+p₃+p₄ = 100 ∧ (l₁ ≤ 100 ∧ l₂ ≤ 100 ∧ l₃ ≤ 100 ∧ l₄ ≤ 100) ∧
    0 < z ∧ z * 400 = 31 * 10000 ∧
    (p₁+p₂)*z < 100*(p₁*l₁ + p₂*l₂) ∧ 100*(p₁*l₁) < p₁*z := by decide

/-- A structural theorem for every update of the released shape. The only
scalar laws required are the two zero-absorption rules. -/
theorem iterated_update_preserves_zero {M : Type u} {S : Type v}
    (zero : S) (mul div : S → S → S) (zeroMul : ∀ x, mul zero x = zero)
    (zeroDiv : ∀ x, div zero x = zero)
    (p like : Nat → M → S) (z : Nat → S)
    (update : ∀ i m, p (i+1) m = div (mul (p i m) (like i m)) (z i))
    {m : M} (absent : p 0 m = zero) : ∀ i, p i m = zero := by
  intro i
  induction i with
  | zero => exact absent
  | succ i ih => rw [update i m, ih,zeroMul,zeroDiv]

end Edition.Observation
#print axioms Edition.Observation.separated_iff_bool_rival
#print axioms Edition.Observation.separated_of_point_decision
#print axioms Edition.Observation.finite_record_two_continuations
#print axioms Edition.Observation.four_world_confirmation
#print axioms Edition.Observation.iterated_update_preserves_zero
