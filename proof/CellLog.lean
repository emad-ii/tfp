import Edition.LogOrder
import PositiveLogGrid

set_option genInjectivity false
namespace CellLog
open Edition.Optimization
open Edition.Arithmetic (mul_assoc)

universe u
variable {X : Type u}

private theorem rightScale (L : List X) (w a : X → Nat) (K : Nat) :
    weightProduct L w (fun i => a i*K) = weightProduct L w a * K^(sumMass L w) :=
  (list_product_congr L w _ _ (fun i _ => Nat.mul_comm (a i) K)).trans
    ((product_rescale L w a K).trans (Nat.mul_comm _ _))

/-- Exact numerator and denominator, with exponents equal to the actual q-counts. -/
theorem components (L : List X) (q p : X → Nat) :
    weightProduct L q (fun i => q i*sumMass L p) = (cost L q p).numerator ∧
    weightProduct L q (fun i => p i*sumMass L q) = (cost L q p).denominator :=
  ⟨rightScale L q q _, rightScale L q p _⟩

/-- A zero exponent contributes one even when its unweighted ratio is undefined. -/
theorem zero_weight (a b Q P : Nat) (h : a=0) :
    (a*P)^a=1 ∧ (b*Q)^a=1 := h ▸ ⟨rfl,rfl⟩

private def positivePart : Nat → Nat
  | 0 => 1
  | n+1 => n+1

private theorem positive (n : Nat) : 0<positivePart n := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ k => exact Nat.zero_lt_succ k

private theorem pos_exact {n : Nat} (h : 0<n) : positivePart n=n := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ k => rfl

/-- Retain honest positive arguments for the separate logarithm routines.
On every active cell of a supported pair both integers are unchanged. -/
def cell (q p : X → Nat) (Q P : Nat) (i : X) : PositiveLog.Ratio :=
  ⟨positivePart (q i*P),positivePart (p i*Q),positive _,positive _⟩

private theorem pos_congr (L : List X) (q a b : X → Nat)
    (h : ∀ i ∈ L, 0<q i → a i=b i) :
    weightProduct L q a=weightProduct L q b := by
  induction L with
  | nil => rfl
  | cons i t ih =>
    change a i^(q i)*weightProduct t q a=b i^(q i)*weightProduct t q b
    rw [ih (fun j hj => h j (.tail _ hj))]
    cases he : q i with
    | zero => rfl
    | succ n => rw [h i (.head _) (he ▸ Nat.zero_lt_succ n)]

theorem cell_components (L : List X) (q p : X → Nat) (hq : 0<sumMass L q)
    (hp : 0<sumMass L p) (s : Supported L q p) :
    let r := cell q p (sumMass L q) (sumMass L p)
    weightProduct L q (fun i => (r i).num)=(cost L q p).numerator ∧
    weightProduct L q (fun i => (r i).den)=(cost L q p).denominator := by
  let r := cell q p (sumMass L q) (sumMass L p)
  exact ⟨(pos_congr L q (fun i => (r i).num) _ (fun i _ hi =>
    pos_exact (Nat.mul_pos hi hp))).trans (components L q p).1,
    (pos_congr L q (fun i => (r i).den) _ (fun i mem hi =>
    pos_exact (Nat.mul_pos (s i mem hi) hq))).trans (components L q p).2⟩

#print axioms components
#print axioms zero_weight
#print axioms cell_components
end CellLog
