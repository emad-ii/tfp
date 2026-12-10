import Edition.RealKLExtension

set_option genInjectivity false
namespace Edition.EventApproximation
open Optimization RealKLExtension
open Arithmetic (mul_assoc)

universe u
variable {X : Type u}

private theorem add_mul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem rearrange (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c,
    Nat.add_assoc c b d, ← Nat.add_assoc a c]

/-- Sum the individual one-sided errors, including the skipped atoms of an
arbitrary event. All denominators and the tolerance stay fixed in the fold. -/
private theorem sum_bound (xs : List X) (q p : X → Nat) (B A j tol : Nat)
    (cells : ∀ i, i ∈ xs → (q i*B)*j ≤ (p i*A)*j + tol) :
    (sumMass xs q*B)*j ≤ (sumMass xs p*A)*j + xs.length*tol := by
  induction xs with
  | nil =>
    change (0*B)*j ≤ (0*A)*j + 0*tol
    rw [Nat.zero_mul B,Nat.zero_mul j]
    exact Nat.zero_le _
  | cons i xs ih =>
    have pair := Nat.add_le_add (cells i (.head _)) (ih fun x hx => cells x (.tail _ hx))
    change ((q i+sumMass xs q)*B)*j ≤ ((p i+sumMass xs p)*A)*j + (xs.length+1)*tol
    rw [add_mul (q i),add_mul (q i*B),add_mul (p i),add_mul (p i*A),Nat.succ_mul]
    rw [rearrange _ tol _ (xs.length*tol), Nat.add_comm tol (xs.length*tol)] at pair
    exact pair

private theorem cancel_length (xs : List X) (q p : X → Nat) (B A h tol : Nat)
    (cells : ∀ i, i ∈ xs → (q i*B)*(xs.length*h) ≤ (p i*A)*(xs.length*h) + tol) :
    (sumMass xs q*B)*h ≤ (sumMass xs p*A)*h + tol := by
  cases xs with
  | nil =>
    change (0*B)*h ≤ (0*A)*h + tol
    rw [Nat.zero_mul B,Nat.zero_mul h]
    exact Nat.zero_le _
  | cons i xs =>
    let N := (i::xs).length
    have assoc (a : Nat) : a*(N*h) = N*(a*h) := by
      rw [← mul_assoc,Nat.mul_comm a N,mul_assoc]
    have total := sum_bound (i::xs) q p B A (N*h) tol cells
    change _ ≤ _ + N*tol at total
    rw [assoc,assoc,← Nat.mul_add] at total
    exact Nat.le_of_mul_le_mul_left total (Nat.zero_lt_succ _)

/-- Coordinate error at inverse tolerance |xs|h suffices for every Boolean
event at inverse tolerance h. The normalized totals are the sums on xs. -/
theorem closeLaw_of_coordinates (xs : List X) (h : Nat) (q p : X → Nat)
    (cells : ∀ i, i ∈ xs → CloseFraction (xs.length*h)
      (q i) (sumMass xs q) (p i) (sumMass xs p)) : CloseLaw xs h q p := by
  intro event
  let A := sumMass xs q
  let B := sumMass xs p
  let select (f : X → Nat) := fun i => if event i then f i else 0
  have selected (i : X) (hi : i ∈ xs) : CloseFraction (xs.length*h) (select q i) A (select p i) B := by
    cases e : event i with
    | true =>
      change CloseFraction _ (if event i then q i else 0) A (if event i then p i else 0) B
      rw [e]
      exact cells i hi
    | false =>
      change CloseFraction _ (if event i then q i else 0) A (if event i then p i else 0) B
      rw [e]
      change (0*B)*(xs.length*h) ≤ (0*A)*(xs.length*h)+A*B ∧
        (0*A)*(xs.length*h) ≤ (0*B)*(xs.length*h)+A*B
      constructor
      · rw [Nat.zero_mul B,Nat.zero_mul (xs.length*h)]
        exact Nat.zero_le _
      · rw [Nat.zero_mul A,Nat.zero_mul (xs.length*h)]
        exact Nat.zero_le _
  exact ⟨cancel_length xs (select q) (select p) B A h (A*B) (fun i hi => (selected i hi).1),
    cancel_length xs (select p) (select q) A B h (A*B) (fun i hi => (selected i hi).2)⟩

/-- A single threshold suffices for all members of a finite list. -/
theorem uniform_threshold (xs : List X) (P : X → Nat → Prop)
    (each : ∀ i, i ∈ xs → ∃ k, ∀ n, k ≤ n → P i n) :
    ∃ k, ∀ n, k ≤ n → ∀ i, i ∈ xs → P i n := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ h => nomatch h⟩
  | cons i xs ih =>
    obtain ⟨k,head⟩ := each i (.head _)
    obtain ⟨l,tail⟩ := ih fun z hz => each z (.tail _ hz)
    refine ⟨k+l, fun n large z mem => ?_⟩
    cases mem with
    | head => exact head n (Nat.le_trans (Nat.le_add_right _ _) large)
    | tail _ hz => exact tail n (Nat.le_trans (Nat.le_add_left _ _) large) z hz

/-- Applying the finite threshold lemma gives event convergence on the same
stages with no selection of a distinguished event. -/
theorem eventually_closeLaw_of_coordinates (xs : List X) (h : Nat) (q p : Nat → X → Nat)
    (each : ∀ i, i ∈ xs → ∃ k, ∀ n, k ≤ n → CloseFraction (xs.length*h)
      (q n i) (sumMass xs (q n)) (p n i) (sumMass xs (p n))) :
    ∃ k, ∀ n, k ≤ n → CloseLaw xs h (q n) (p n) := by
  obtain ⟨k,all⟩ := uniform_threshold xs _ each
  exact ⟨k,fun n large => closeLaw_of_coordinates xs h (q n) (p n) (all n large)⟩

end Edition.EventApproximation

#print axioms Edition.EventApproximation.closeLaw_of_coordinates
#print axioms Edition.EventApproximation.uniform_threshold
#print axioms Edition.EventApproximation.eventually_closeLaw_of_coordinates
