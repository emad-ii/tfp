import Edition.FiniteRecords.PosteriorWindow
set_option genInjectivity false
namespace TreeLift
open NativeTree

theorem sum_mono {H : Type} (xs : List H) (a b : H → Nat)
    (le : ∀ i ∈ xs, a i ≤ b i) : sum a xs ≤ sum b xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le x List.mem_cons_self)
      (ih (fun i hi => le i (List.mem_cons_of_mem _ hi)))

theorem sum_cong {H : Type} (xs : List H) (a b : H → Nat)
    (eq : ∀ i ∈ xs, a i = b i) : sum a xs = sum b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a x + sum a xs = b x + sum b xs
    rw [eq x List.mem_cons_self, ih (fun i hi => eq i (List.mem_cons_of_mem _ hi))]

theorem sum_mul_left {H : Type} (xs : List H) (f : H → Nat) (n : Nat) :
    sum (fun i => n*f i) xs = n*sum f xs := by
  induction xs with
  | nil => exact (Nat.mul_zero n).symm
  | cons x xs ih =>
    change n*f x + sum (fun i => n*f i) xs = n*(f x+sum f xs)
    rw [ih, mul_add0]

theorem sum_mux {H : Type} (xs : List H) (a b : H → Nat) :
    sum (fun x => a x+b x) xs = sum a xs+sum b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (a x+b x)+sum (fun i => a i+b i) xs = (a x+sum a xs)+(b x+sum b xs)
    rw [ih, Nat.add_assoc, Nat.add_left_comm (b x) (sum a xs), ← Nat.add_assoc]

theorem sum_swap {A H : Type} (xs : List A) (ys : List H) (f : A → H → Nat) :
    sum (fun x => sum (f x) ys) xs = sum (fun y => sum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change 0=0+sum (fun _ => 0) ys
      have z : (0:Nat) = sum (fun _ : H => 0) ys := ih
      rw [← z]
  | cons x xs ih =>
    change sum (f x) ys + sum (fun i => sum (f i) ys) xs =
      sum (fun y => f x y + sum (fun i => f i y) xs) ys
    rw [sum_mux, ih]

def SafeCut {A H : Type} (xs : List A) (ys : List H)
    (p : A → Nat) (t : H → A → Nat) :
    {n : Nat} → Cut A n → Nat → (H → Nat) → Prop
  | _, .none, _, _ => True
  | _, .stop, P, T => P ≤ sum T ys
  | _, .split next, P, T =>
    ∀ a ∈ xs, SafeCut xs ys p t (next a) (P*p a) (fun j => T j*t j a)

theorem liftCut {A H : Type} (xs : List A) (ys : List H)
    (p : A → Nat) (t : H → A → Nat) (cap : Nat)
    {n : Nat} (shape : Cut A n) (P : Nat) (T : H → Nat)
    (safe : SafeCut xs ys p t shape P T) :
    P * weight xs p cap shape ≤ sum (fun j => T j * weight xs (t j) cap shape) ys := by
  induction shape generalizing P T with
  | none =>
    change P*0 ≤ _
    rw [Nat.mul_zero]
    exact Nat.zero_le _
  | @stop k =>
    change P*cap^k ≤ sum (fun j => T j*cap^k) ys
    have e : sum (fun j => T j*cap^k) ys = cap^k * sum T ys := by
      rw [← sum_mul_left]
      exact sum_cong _ _ _ (fun j _ => Nat.mul_comm _ _)
    rw [e, Nat.mul_comm (cap^k)]
    exact Nat.mul_le_mul_right _ safe
  | @split n next ih =>
    change P * sum (fun a => p a * weight xs p cap (next a)) xs ≤
      sum (fun j => T j * sum (fun a => t j a * weight xs (t j) cap (next a)) xs) ys
    rw [← sum_mul_left]
    have right : sum (fun j => T j * sum (fun a => t j a * weight xs (t j) cap (next a)) xs) ys =
       sum (fun a => sum (fun j => (T j*t j a) * weight xs (t j) cap (next a)) ys) xs := by
      rw [sum_swap]
      apply sum_cong
      intro j _
      rw [← sum_mul_left]
      exact sum_cong _ _ _ (fun a _ => (mul_assoc0 _ _ _).symm)
    rw [right]
    apply sum_mono
    intro a ha
    rw [← mul_assoc0]
    exact ih a _ _ (safe a ha)

#print axioms liftCut
end TreeLift
