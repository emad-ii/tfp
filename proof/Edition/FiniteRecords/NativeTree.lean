import Init
set_option genInjectivity false
namespace NativeTree

def sum {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => f a + sum f xs

theorem add_mul0 (a b c : Nat) : (a+b)*c = a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    calc
      (a+b)*(c+1) = (a*c+b*c)+(a+b) := by rw [Nat.mul_succ, ih]
      _ = (a*c+a)+(b*c+b) := by
        rw [Nat.add_assoc, Nat.add_left_comm (b*c) a, ← Nat.add_assoc]
      _ = a*(c+1)+b*(c+1) := by rw [Nat.mul_succ, Nat.mul_succ]

theorem mul_add0 (a b c : Nat) : a*(b+c) = a*b+a*c := by
  calc
    a*(b+c) = (b+c)*a := Nat.mul_comm _ _
    _ = b*a+c*a := add_mul0 b c a
    _ = a*b+a*c := by rw [Nat.mul_comm b a, Nat.mul_comm c a]

theorem mul_assoc0 (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [Nat.mul_succ, Nat.mul_succ b c, mul_add0, ih]

theorem sum_weighted_le {A : Type} (w f : A → Nat) (cap : Nat)
    (xs : List A) (h : ∀ a ∈ xs, f a ≤ cap) :
    sum (fun a => w a * f a) xs ≤ sum w xs * cap := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have htail : ∀ z ∈ xs, f z ≤ cap := fun z hz => h z (List.mem_cons_of_mem _ hz)
    change w a * f a + sum (fun z => w z * f z) xs ≤ (w a + sum w xs) * cap
    rw [add_mul0]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h a List.mem_cons_self)) (ih htail)

inductive Cut (A : Type) : Nat → Type where
  | none {n : Nat} : Cut A n
  | stop {n : Nat} : Cut A n
  | split {n : Nat} (next : A → Cut A n) : Cut A (n+1)

def weight {A : Type} (xs : List A) (w : A → Nat) (cap : Nat) :
    {n : Nat} → Cut A n → Nat
  | _, .none => 0
  | n, .stop => cap ^ n
  | _, .split next => sum (fun a => w a * weight xs w cap (next a)) xs

theorem cut_bound {A : Type} (xs : List A) (w : A → Nat) (cap : Nat)
    (h : sum w xs ≤ cap) {n : Nat} (t : Cut A n) :
    weight xs w cap t ≤ cap^n := by
  induction t with
  | none => exact Nat.zero_le _
  | stop => exact Nat.le_refl _
  | @split n next ih =>
      change sum (fun a => w a * weight xs w cap (next a)) xs ≤ cap^(n+1)
      exact Nat.le_trans (sum_weighted_le w (fun a => weight xs w cap (next a)) _
        xs (fun a _ => ih a))
        (by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h)

inductive Delayed (A : Type) (m : Nat) : Nat → Type where
  | immediate (t : Cut A m) : Delayed A m 0
  | later {n : Nat} (next : A → Delayed A m n) : Delayed A m (n+1)

def delayedWeight {A : Type} (xs : List A) (w : A → Nat) (cap : Nat) {m : Nat} :
    {n : Nat} → Delayed A m n → Nat
  | _, .immediate t => weight xs w cap t
  | _, .later next => sum (fun a => w a * delayedWeight xs w cap (next a)) xs

theorem delayed_bound {A : Type} (xs : List A) (w : A → Nat) (cap : Nat)
    (h : sum w xs ≤ cap) {m n : Nat} (t : Delayed A m n) :
    delayedWeight xs w cap t ≤ (sum w xs)^n * cap^m := by
  induction t with
  | immediate t =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact cut_bound xs w cap h t
  | @later n next ih =>
    change sum (fun a => w a * delayedWeight xs w cap (next a)) xs ≤
      (sum w xs)^(n+1) * cap^m
    have est := sum_weighted_le w (fun a => delayedWeight xs w cap (next a)) _
      xs (fun a _ => ih a)
    rw [← mul_assoc0, Nat.mul_comm (sum w xs) ((sum w xs)^n), ← Nat.pow_succ] at est
    exact est

#print axioms add_mul0
#print axioms sum_weighted_le
#print axioms cut_bound
#print axioms delayed_bound
end NativeTree
