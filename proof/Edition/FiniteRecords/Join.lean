import Edition.FiniteRecords.TreeLift
set_option genInjectivity false
namespace Join
open NativeTree PosteriorWindow TreeLift

def flatten {A : Type} {m : Nat} : {n : Nat} → Delayed A m n → Cut A (m+n)
  | _, .immediate t => t
  | _, .later next => .split (fun a => flatten (next a))

theorem flatten_weight {A : Type} (xs : List A) (p : A → Nat) (cap : Nat)
    {m n : Nat} (d : Delayed A m n) :
    weight xs p cap (flatten d) = delayedWeight xs p cap d := by
  induction d with
  | immediate _ => rfl
  | later next ih =>
    change sum (fun a => p a * weight xs p cap (flatten (next a))) xs =
      sum (fun a => p a * delayedWeight xs p cap (next a)) xs
    exact sum_cong _ _ _ (fun a _ => congrArg (Nat.mul (p a)) (ih a))

theorem extend {A : Type} (p : A → Nat) (P : Nat) (a : A) (h : List A) :
    P * likelihood p (a::h) = (P * likelihood p h)*p a := by
  change P*(p a*likelihood p h) = (P*likelihood p h)*p a
  rw [Nat.mul_comm (p a), ← mul_assoc0]

theorem safe_congr {A H : Type} (xs : List A) (ys : List H)
    (p : A → Nat) (t : H → A → Nat) {n : Nat} (cut : Cut A n)
    {P P' : Nat} {T T' : H → Nat} (ok : SafeCut xs ys p t cut P T)
    (ep : P=P') (et : ∀ j, T j=T' j) : SafeCut xs ys p t cut P' T' := by
  induction cut generalizing P P' T T' with
  | none => exact True.intro
  | stop =>
    change P ≤ sum T ys at ok
    change P' ≤ sum T' ys
    rw [← ep, ← sum_cong ys T T' (fun j _ => et j)]
    exact ok
  | split next ih =>
    intro a ha
    exact ih a (ok a ha) (congrArg (fun v => v*p a) ep)
      (fun j => congrArg (fun v => v*t j a) (et j))

theorem first_is_safe {A H : Type} (xs : List A) (ys : List H)
    (p : A → Nat) (t : H → A → Nat) (alarm : List A → Bool)
    (c d : Nat)
    (localBound : ∀ h, alarm h = true →
       c * likelihood p h ≤ sum (fun j => d*likelihood (t j) h) ys)
    (n : Nat) (h : List A) :
    SafeCut xs ys p t (firstFailure alarm n h) (c*likelihood p h)
      (fun j => d*likelihood (t j) h) := by
  induction n generalizing h with
  | zero =>
    change SafeCut xs ys p t (if alarm h then Cut.stop else Cut.none) _ _
    cases e : alarm h
    · exact True.intro
    · exact localBound h e
  | succ n ih =>
    change SafeCut xs ys p t (if alarm h then Cut.stop else
      Cut.split (fun a => firstFailure alarm n (a::h))) _ _
    cases e : alarm h
    · intro a _
      exact safe_congr xs ys p t _ (ih (a::h)) (extend p c a h)
        (fun j => extend (t j) d a h)
    · exact localBound h e

theorem delayed_is_safe {A H : Type} (xs : List A) (ys : List H)
    (p : A → Nat) (t : H → A → Nat) (alarm : List A → Bool)
    (c d : Nat)
    (localBound : ∀ h, alarm h = true →
       c * likelihood p h ≤ sum (fun j => d*likelihood (t j) h) ys)
    (N m : Nat) (h : List A) :
    SafeCut xs ys p t (flatten (fromPrefix alarm m N h)) (c*likelihood p h)
      (fun j => d*likelihood (t j) h) := by
  induction N generalizing h with
  | zero => exact first_is_safe xs ys p t alarm c d localBound m h
  | succ n ih =>
    intro a _
    exact safe_congr xs ys p t _ (ih (a::h)) (extend p c a h)
      (fun j => extend (t j) d a h)

theorem finite_window {A H : Type} (xs : List A) (ys : List H)
    (p : A → Nat) (t : H → A → Nat) (alarm : List A → Bool)
    (c d cap : Nat)
    (localBound : ∀ h, alarm h = true →
       c * likelihood p h ≤ sum (fun j => d*likelihood (t j) h) ys)
    (budget : ∀ j ∈ ys, sum (t j) xs ≤ cap)
    (N m : Nat) :
    c * delayedWeight xs p cap (fromPrefix alarm m N []) ≤
      sum (fun j => d*((sum (t j) xs)^N * cap^m)) ys := by
  let tree := fromPrefix alarm m N []
  have safe := delayed_is_safe xs ys p t alarm c d localBound N m []
  have output := liftCut xs ys p t cap (flatten tree) _ _ safe
  rw [flatten_weight, likelihood, Nat.mul_one] at output
  apply Nat.le_trans output
  apply sum_mono
  intro j hj
  rw [flatten_weight, likelihood, Nat.mul_one]
  exact Nat.mul_le_mul_left _ (delayed_bound xs (t j) cap (budget j hj) tree)

#print axioms finite_window
end Join
