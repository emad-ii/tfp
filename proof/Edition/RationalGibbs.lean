import Edition.Optimization
import Edition.IntegerAMGM

/-! Arbitrary rational finite histograms. The likelihood-ratio coordinates are
those of the edition's optimization module. -/
namespace Edition.RationalGibbs
open Edition.Arithmetic Edition.Optimization
universe u
variable {X : Type u}

private theorem leftSwap (a b c : Nat) : a*(b*c) = b*(a*c) :=
  (mul_assoc _ _ _).symm.trans ((congrArg (· * c) (Nat.mul_comm a b)).trans (mul_assoc _ _ _))

/-- One positive integer clears all positive source counts. Marked labels need
no equality decision: only their natural counts are compared. -/
private theorem denominators (xs : List X) (q : X → Nat) :
    ∃ D, 0 < D ∧ ∃ c : X → Nat, ∀ i, i ∈ xs → 0 < q i → q i*c i = D := by
  induction xs with
  | nil => exact ⟨1,Nat.zero_lt_one,fun _ => 1,fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨D,hD,c,hc⟩ := ih
    cases qx : q x with
    | zero =>
      refine ⟨D,hD,c,?_⟩
      intro i hi pos
      cases hi with
      | head => exact False.elim (Nat.not_lt_zero _ (qx ▸ pos))
      | tail _ h => exact hc _ h pos
    | succ n =>
      refine ⟨(n+1)*D,Nat.mul_pos (Nat.zero_lt_succ _) hD,
        fun i => if q i = n+1 then D else (n+1)*c i,?_⟩
      intro i hi pos
      change q i * (if q i = n+1 then D else (n+1)*c i) = (n+1)*D
      by_cases e : q i = n+1
      · rw [ite_eq_left e, e]
      · rw [ite_eq_right e,leftSwap, hc i (by cases hi with
        | head => exact False.elim (e qx)
        | tail _ h => exact h) pos]

/-- Add n copies of t before a list. -/
private def copies (t : Nat) (tail : List Nat) : Nat → List Nat
  | 0 => tail
  | n+1 => t :: copies t tail n

private theorem copies_count (t : Nat) (ys : List Nat) (n : Nat) :
    (copies t ys n).length = n + ys.length := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem copies_sum (t : Nat) (ys : List Nat) (n : Nat) :
    (copies t ys n).sum = n*t + ys.sum := by
  induction n with
  | zero => exact ((congrArg (· + ys.sum) (Nat.zero_mul t)).trans (Nat.zero_add _)).symm
  | succ n ih =>
    change t + (copies t ys n).sum = _
    rw [ih,Nat.succ_mul,Nat.add_comm (n*t) t,Nat.add_assoc]

private theorem copies_prod (t : Nat) (ys : List Nat) (n : Nat) :
    (copies t ys n).prod = t^n * ys.prod := by
  induction n with
  | zero => exact (Nat.one_mul _).symm
  | succ n ih =>
    change t * (copies t ys n).prod = _
    rw [ih,Nat.pow_succ,Nat.mul_comm (t^n) t,mul_assoc]

private theorem copies_tail {v : Nat} {ys : List Nat} (h : v ∈ ys) (t n : Nat) :
    v ∈ copies t ys n := by
  induction n with
  | zero => exact h
  | succ n ih => exact .tail t ih

private theorem copies_head (t : Nat) (ys : List Nat) {n : Nat} (h : 0 < n) :
    t ∈ copies t ys n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact .head _

/-- Expanded weighted sample. Atom i contributes q i copies of its cleared reading. -/
private def sample (q read : X → Nat) : List X → List Nat
  | [] => []
  | x::xs => copies (read x) (sample q read xs) (q x)

private theorem sample_count (xs : List X) (q read : X → Nat) :
    (sample q read xs).length = sumMass xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (copies_count _ _ _).trans (congrArg (q x + ·) ih)

private theorem sample_sum (xs : List X) (q read : X → Nat) :
    (sample q read xs).sum = weightedSum xs q read := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (copies_sum _ _ _).trans (congrArg (q x*read x + ·) ih)

private theorem sample_prod (xs : List X) (q read : X → Nat) :
    (sample q read xs).prod = weightProduct xs q read := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (copies_prod _ _ _).trans (congrArg (read x^q x * ·) ih)

private theorem in_sample (xs : List X) (q read : X → Nat) {i : X}
    (hi : i ∈ xs) (hq : 0 < q i) : read i ∈ sample q read xs := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    cases hi with
    | head => exact copies_head _ _ hq
    | tail _ h => exact copies_tail (ih h) _ _

private theorem sum_bound (xs : List X) (f g : X → Nat) (h : ∀ i, i ∈ xs → f i ≤ g i) :
    sumMass xs f ≤ sumMass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x (.head _)) (ih (fun i hi => h i (.tail _ hi)))

private theorem equality_from_totals (xs : List X) (f g : X → Nat)
    (h : ∀ i, i ∈ xs → f i ≤ g i) (e : sumMass xs f = sumMass xs g) :
    ∀ i, i ∈ xs → f i = g i := by
  induction xs with
  | nil => intro _ hi; cases hi
  | cons x xs ih =>
    have tailLe (i) (hi : i ∈ xs) := h i (.tail x hi)
    have hx := h x (.head _)
    have ht := sum_bound xs f g tailLe
    change f x + sumMass xs f = g x + sumMass xs g at e
    have forbid : ¬ f x + sumMass xs f < g x + sumMass xs g := fun lt => Nat.lt_irrefl _ (e ▸ lt)
    have eqx := (Nat.lt_or_eq_of_le hx).resolve_left (fun lt => forbid (Nat.add_lt_add_of_lt_of_le lt ht))
    have eqTail := (Nat.lt_or_eq_of_le ht).resolve_left (fun lt => forbid (Nat.add_lt_add_of_le_of_lt hx lt))
    intro i hi
    cases hi with
    | head => exact eqx
    | tail _ hh => exact ih tailLe eqTail i hh

private theorem mul_le_cancel {a x y : Nat} (ha : 0<a) (h : a*x ≤ a*y) : x ≤ y :=
  Nat.le_of_not_lt (fun hh => Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left hh ha))

private theorem mul_eq_cancel {a x y : Nat} (ha : 0<a) (h : a*x = a*y) : x = y :=
  Nat.le_antisymm (mul_le_cancel ha (Nat.le_of_eq h)) (mul_le_cancel ha (Nat.le_of_eq h.symm))

private theorem weight_mul (xs : List X) (q a b : X → Nat) :
    weightProduct xs q a * weightProduct xs q b = weightProduct xs q (fun i => a i*b i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (a i^q i * _) * (b i^q i * _) = (a i*b i)^q i * _
    rw [shuffle, ih, product_power]

private theorem weight_congr_live (xs : List X) (q a b : X → Nat)
    (eq : ∀ i, i ∈ xs → 0 < q i → a i = b i) : weightProduct xs q a = weightProduct xs q b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change _ * weightProduct xs q a = _ * weightProduct xs q b
    have hh : a i ^ q i = b i ^ q i := by
      cases e : q i with
      | zero => rfl
      | succ n => exact congrArg (· ^ (n+1)) (eq i (.head _) (e ▸ Nat.zero_lt_succ _))
    exact (congrArg (· * weightProduct xs q a) hh).trans
      (congrArg (b i ^ q i * ·) (ih (fun j hj => eq j (.tail i hj))))

/-- The common denominator argument, including the strictness converse for a
zero divergence, with all integer factors retained. -/
private theorem bounded_with_equality (xs : List X) (q p : X → Nat)
    (_hN : 0 < sumMass xs q) (hM : 0 < sumMass xs p) :
    (cost xs q p).denominator ≤ (cost xs q p).numerator ∧
    ((cost xs q p).denominator = (cost xs q p).numerator →
      ∀ i, i ∈ xs → q i * sumMass xs p = p i * sumMass xs q) := by
  let N := sumMass xs q
  let M := sumMass xs p
  let W := weightProduct xs q q
  let V := weightProduct xs q p
  change V*N^N ≤ W*M^N ∧ (V*N^N = W*M^N → _)
  obtain ⟨D,hD,c,hc⟩ := denominators xs q
  let read := fun i => N*p i*c i
  let ys := sample q read xs
  let T := D*M
  have len : ys.length = N := sample_count xs q read
  have point (i) (hi : i ∈ xs) (pos : 0 < q i) :
      q i * read i = (N*D)*p i := by
    change q i * ((N * p i) * c i) = _
    rw [leftSwap, hc i hi pos, mul_assoc N (p i) D, Nat.mul_comm (p i) D, mul_assoc]
  have bound : ys.sum ≤ ys.length*T := by
    rw [len,sample_sum]
    have l := sum_bound xs (fun i => q i*read i) (fun i => (N*D)*p i) (by
      intro i hi
      cases h : q i with
      | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
      | succ n => exact Nat.le_of_eq (h ▸ point i hi (h ▸ Nat.zero_lt_succ _)))
    change sumMass xs (fun i => q i * read i) ≤ N*(D*M)
    exact Nat.le_trans l (Nat.le_of_eq ((mass_rescale xs p (N*D)).trans (mul_assoc N D M)))
  obtain ⟨boundProd,eqCase⟩ := IntegerAMGM.arithmetic_geometric ys (Nat.mul_pos hD hM) bound
  rw [len] at boundProd eqCase
  have combine : W*ys.prod = D^N*(V*N^N) := by
    rw [sample_prod, weight_mul,
      weight_congr_live xs q (fun i => q i*read i) (fun i => (N*D)*p i) point,
      product_rescale, product_power]
    change (N^N * D^N)*V = _
    rw [Nat.mul_comm (N^N) (D^N),mul_assoc,Nat.mul_comm (N^N) V]
  have cap : W*T^N = D^N*(W*M^N) := by
    change W*(D*M)^N = _
    rw [product_power,leftSwap]
  have cross : D^N*(V*N^N) ≤ D^N*(W*M^N) :=
    combine ▸ cap ▸ Nat.mul_le_mul_left W boundProd
  refine ⟨mul_le_cancel (Nat.pow_pos hD) cross, ?_⟩
  intro eq
  have hW : 0 < W := (product_positive_iff xs q q).mpr (fun _ _ h => h)
  have top : ys.prod = T^N :=
    mul_eq_cancel hW (combine.trans ((congrArg (D^N * ·) eq).trans cap.symm))
  have allRead := eqCase.mp top
  have small (i) (hi : i ∈ xs) : M*q i ≤ N*p i := by
    cases h : q i with
    | zero => exact Nat.zero_le _
    | succ n =>
      have pos : 0 < q i := h ▸ Nat.zero_lt_succ _
      have hit := allRead _ (in_sample xs q read hi pos)
      have same : D*(M*q i) = D*(N*p i) := calc
        _ = q i*T := (mul_assoc _ _ _).symm.trans (Nat.mul_comm _ _)
        _ = q i*read i := congrArg (q i * ·) hit.symm
        _ = (N*D)*p i := point _ hi pos
        _ = _ := (mul_assoc _ _ _).trans (leftSwap _ _ _)
      exact h ▸ Nat.le_of_eq (mul_eq_cancel hD same)
  have totals : sumMass xs (fun i => M*q i) = sumMass xs (fun i => N*p i) :=
    (mass_rescale xs q M).trans ((Nat.mul_comm M N).trans (mass_rescale xs p N).symm)
  intro i hi
  exact (Nat.mul_comm _ _).trans ((equality_from_totals xs _ _ small totals i hi).trans (Nat.mul_comm _ _))

theorem cost_nonneg (xs : List X) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) :
    (cost xs q p).denominator ≤ (cost xs q p).numerator :=
  (bounded_with_equality xs q p hq hp).1

theorem cost_eq_one_iff (xs : List X) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) :
    (cost xs q p).denominator = (cost xs q p).numerator ↔
      ∀ i, i ∈ xs → q i * sumMass xs p = p i * sumMass xs q := by
  refine ⟨(bounded_with_equality xs q p hq hp).2, ?_⟩
  intro agree
  let N := sumMass xs q
  let M := sumMass xs p
  have e := list_product_congr xs q (fun i => N*p i) (fun i => M*q i)
    (fun i hi => (Nat.mul_comm _ _).trans ((agree i hi).symm.trans (Nat.mul_comm _ _)))
  rw [product_rescale,product_rescale] at e
  exact (Nat.mul_comm _ _).trans (e.trans (Nat.mul_comm _ _))

#print axioms leftSwap
#print axioms denominators
#print axioms copies
#print axioms copies_count
#print axioms copies_sum
#print axioms copies_prod
#print axioms copies_tail
#print axioms copies_head
#print axioms sample
#print axioms sample_count
#print axioms sample_sum
#print axioms sample_prod
#print axioms in_sample
#print axioms sum_bound
#print axioms equality_from_totals
#print axioms mul_le_cancel
#print axioms mul_eq_cancel
#print axioms weight_mul
#print axioms weight_congr_live
#print axioms bounded_with_equality
#print axioms cost_nonneg
#print axioms cost_eq_one_iff
end Edition.RationalGibbs

