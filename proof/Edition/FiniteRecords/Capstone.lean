import Edition.FiniteRecords.Join
set_option genInjectivity false
namespace Capstone
open NativeTree PosteriorWindow TreeLift Join

theorem sum_dominates {H : Type} (xs : List H) (f : H → Nat)
    (j : H) (here : j ∈ xs) : f j ≤ sum f xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil here)
  | cons x xs ih =>
    cases here with
    | head => exact Nat.le_add_right _ _
    | tail _ there => exact Nat.le_trans (ih there) (Nat.le_add_left _ _)

theorem cross_likelihood {A : Type} (p q t : A → Nat)
    (cell : ∀ a, p a*q a ≤ t a*t a) (h : List A) :
    likelihood p h*likelihood q h ≤ likelihood t h*likelihood t h := by
  have reorder (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by
    rw [mul_assoc0, ← mul_assoc0 b, Nat.mul_comm b c, mul_assoc0 c, ← mul_assoc0]
  induction h with
  | nil => exact Nat.le_refl _
  | cons a h ih =>
    change (p a*likelihood p h)*(q a*likelihood q h) ≤
      (t a*likelihood t h)*(t a*likelihood t h)
    rw [reorder (p a) (likelihood p h) (q a) (likelihood q h),
      reorder (t a) (likelihood t h) (t a) (likelihood t h)]
    exact Nat.mul_le_mul (cell a) ih

/-- Finite exponent bound on the actual posterior alarm made from the
same prior and finite likelihood counts. Each rival's probe row is a
nonnegative overlap witness with an explicit subnormalization. -/
theorem actual_posterior_window {A H : Type} (xs : List A) (ys : List H)
    (rows probe : H → A → Nat) (prior : H → Nat) (truth : H)
    (U cap lo hi N m : Nat)
    (priorUpper : ∀ j, prior j ≤ U)
    (probeCell : ∀ j ∈ ys, ∀ a, rows truth a*rows j a ≤ probe j a*probe j a)
    (probeBudget : ∀ j ∈ ys, sum (probe j) xs ≤ cap) :
    (lo*prior truth) * delayedWeight xs (rows truth) cap
      (fromPrefix (posteriorAlarm rows prior truth ys lo hi) m N []) ≤
      sum (fun j => (hi*U)*((sum (probe j) xs)^N*cap^m)) ys := by
  apply finite_window xs ys (rows truth) probe
    (posteriorAlarm rows prior truth ys lo hi) (lo*prior truth) (hi*U) cap
    _ probeBudget
  intro h alarm
  let P := likelihood (rows truth) h
  let Q := fun j => likelihood (rows j) h
  let T := fun j => likelihood (probe j) h
  let A0 := prior truth*P
  let B := fun j => prior j*Q j
  let Z := A0 + sum B ys
  have hh : 0<Z ∧ lo*Z≤hi*sum B ys := (badPosterior_iff _ _ _ _).mp alarm
  have result := point_alarm_mass ys B Q T A0 P Z U lo hi hh.1
    (Nat.mul_le_mul_right P (priorUpper truth)) (Nat.le_add_right _ _)
    (fun j _ => Nat.mul_le_mul_right (Q j) (priorUpper j))
    (fun j hj => Nat.le_trans (sum_dominates ys B j hj) (Nat.le_add_left _ _))
    (fun j hj => cross_likelihood (rows truth) (rows j) (probe j) (probeCell j hj) h) hh.2
  change (lo*prior truth)*P ≤ sum (fun j => (hi*U)*T j) ys
  rw [mul_assoc0, sum_mul_left, mul_assoc0]
  exact result

#print axioms sum_dominates
#print axioms cross_likelihood
#print axioms actual_posterior_window
end Capstone
