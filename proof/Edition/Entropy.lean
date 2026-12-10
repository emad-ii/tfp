import Edition.NatArithmetic

/-! Finite entropy on multiplicities that are powers of two. Each score is a
pair of natural totals. Their signed difference is the base-two relative
entropy numerator when both count tables have the same positive total mass. -/

namespace Edition.Entropy

private theorem mulSum (a b c : Nat) : (a+b)*c = a*c + b*c := by
  calc
    (a+b)*c = c*(a+b) := Nat.mul_comm _ _
    _ = c*a + c*b := Nat.mul_add _ _ _
    _ = a*c + b*c := by rw [Nat.mul_comm c a, Nat.mul_comm c b]

private theorem fourAdd (a b c d : Nat) : a+b+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc a b, Nat.add_left_comm b c, ← Nat.add_assoc a c]

private theorem scaledSplit (a b c d : Nat) : (a*b)*(c+d) = b*(a*c) + a*(b*d) := by
  have x : (a*b)*c = b*(a*c) :=
    (congrArg (· * c) (Nat.mul_comm a b)).trans (Edition.Arithmetic.mul_assoc b a c)
  rw [Nat.mul_add, x, Edition.Arithmetic.mul_assoc a b d]

theorem twoPow_add (a b : Nat) : 2^(a+b) = 2^a * 2^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih => exact (congrArg (· * 2) ih).trans (Edition.Arithmetic.mul_assoc _ _ 2)

/-- A supported cell records both positive multiplicities by their exponents.
An absent final atom may have zero reference mass or a positive reference mass. -/
inductive Cell where
  | absent (reference : Option Nat)
  | live (finalExp referenceExp : Nat)

def weight : Cell → Nat
  | .absent _ => 0
  | .live n _ => 2^n

def referenceWeight : Cell → Nat
  | .absent none => 0
  | .absent (some n) => 2^n
  | .live _ n => 2^n

def bits (final : Bool) : Cell → Nat
  | .absent _ => 0
  | .live n m => if final then n else m

def term (final : Bool) (c : Cell) : Nat := weight c * bits final c

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + total f xs

def score (final : Bool) (cells : List Cell) : Nat := total (term final) cells

/-- Multiply optional reference multiplicities in exponent coordinates. -/
def refProduct : Option Nat → Option Nat → Option Nat
  | none, _ => none
  | some _, none => none
  | some a, some b => some (a+b)

def tensor : Cell → Cell → Cell
  | .live a b, .live c d => .live (a+c) (b+d)
  | .live _ b, .absent y => .absent (refProduct (some b) y)
  | .absent x, .live _ d => .absent (refProduct x (some d))
  | .absent x, .absent y => .absent (refProduct x y)

theorem weight_tensor (x y : Cell) : weight (tensor x y) = weight x * weight y := by
  cases x <;> cases y <;> first | rfl | exact (Nat.zero_mul _).symm | exact twoPow_add _ _

theorem referenceWeight_tensor (x y : Cell) :
    referenceWeight (tensor x y) = referenceWeight x * referenceWeight y := by
  cases x with
  | live a b =>
    cases y with
    | live c d => exact twoPow_add b d
    | absent y => cases y <;> first | rfl | exact twoPow_add _ _
  | absent x =>
    cases y with
    | live c d => cases x <;> first | exact (Nat.zero_mul _).symm | exact twoPow_add _ _
    | absent y => cases x <;> cases y <;>
        first | rfl | exact (Nat.zero_mul _).symm | exact twoPow_add _ _

theorem term_tensor (final : Bool) (x y : Cell) :
    term final (tensor x y) = weight y * term final x + weight x * term final y := by
  cases x with
  | absent x =>
    cases y with
    | absent y => rfl
    | live a b =>
      exact ((Nat.zero_add _).trans (Nat.zero_mul (term final (.live a b)))).symm
  | live a b =>
    cases y with
    | absent y => exact (congrArg (· + 0) (Nat.zero_mul (term final (.live a b)))).symm
    | live c d =>
      cases final <;> change 2^(a+c) * _ = _ <;> rw [twoPow_add] <;> exact scaledSplit _ _ _ _

private theorem total_append {α : Type} (f : α → Nat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg (f x + ·) ih).trans (Nat.add_assoc _ _ _).symm

theorem row_chain (side : Bool) (c : Cell) (row : List Cell) :
    score side (row.map (tensor c)) = total weight row * term side c + weight c * score side row := by
  induction row with
  | nil => exact (Nat.zero_mul (term side c)).symm
  | cons d ds ih =>
    change term side (tensor c d) + score side (ds.map (tensor c)) = _
    rw [term_tensor, ih]
    change _ = (weight d + total weight ds) * term side c + weight c * (term side d + score side ds)
    rw [mulSum, Nat.mul_add]
    exact fourAdd _ _ _ _

abbrev Branch := Cell × List Cell

def flatten : List Branch → List Cell
  | [] => []
  | (c,row)::xs => row.map (tensor c) ++ flatten xs

/-- Common total in all conditional rows for a specified mass coordinate. -/
def RowsAt (f : Cell → Nat) (m : Nat) : List Branch → Prop
  | [] => True
  | (_,row)::xs => total f row = m ∧ RowsAt f m xs

abbrev RowsOfMass := RowsAt weight

/-- One chain identity for each side of the signed numerator. The row-total
hypothesis is the cleared-denominator form of conditional normalization. -/
theorem chain (side : Bool) (m : Nat) (xs : List Branch) (hm : RowsOfMass m xs) :
    score side (flatten xs) =
      m * total (fun b : Branch => term side b.1) xs +
      total (fun b : Branch => weight b.1 * score side b.2) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨c,row⟩ := p
    change total (term side) (row.map (tensor c) ++ flatten xs) = _
    rw [total_append]
    change score side (row.map (tensor c)) + score side (flatten xs) = _
    rw [row_chain, hm.1, ih hm.2]
    change _ = m * (term side c + total _ xs) + (weight c * score side row + total _ xs)
    rw [Nat.mul_add]
    exact fourAdd _ _ _ _

/-- A point experiment that composes independent uniform choices fixes the
score on all powers of two from the single two-way experiment. -/
theorem binary_point_score (s : Nat → Nat) (self : s 1 = 0)
    (compose : ∀ m n, 0 < m → 0 < n → s (m*n) = s m + s n)
    (n : Nat) : s (2^n) = s 2 * n := by
  induction n with
  | zero => exact self
  | succ n ih =>
    exact (compose (2^n) 2 (Nat.two_pow_pos n) (Nat.zero_lt_succ _)).trans
      (congrArg (· + s 2) ih)

/-! The discrete tangent inequality gives a finite Gibbs proof with no
logarithm, convexity theorem, or real-valued arithmetic as a premise. -/

private theorem strict_term (a b : Nat) (h : b < a) :
    weight (.live a b) + term false (.live a b) <
      referenceWeight (.live a b) + term true (.live a b) := by
  change 2^a + 2^a*b < 2^b + 2^a*a
  have left : 2^a + 2^a*b = 2^a*(b+1) := Nat.add_comm _ _
  exact left ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^a) h)
    (Nat.lt_add_of_pos_left (Nat.two_pow_pos b))

theorem cell_bound (c : Cell) : weight c + term false c ≤ referenceWeight c + term true c := by
  cases c with
  | absent y => exact Nat.zero_le _
  | live a b =>
    cases Nat.lt_or_ge b a with
    | inl h => exact Nat.le_of_lt (strict_term a b h)
    | inr h =>
      obtain ⟨k,rfl⟩ := Nat.le.dest h
      change 2^a + 2^a*(a+k) ≤ 2^(a+k) + 2^a*a
      calc
        _ = 2^a*a + 2^a*(k+1) := by
          rw [Nat.mul_add, Nat.mul_succ]
          exact (Nat.add_comm _ _).trans (Nat.add_assoc _ _ _)
        _ ≤ 2^a*a + 2^a * 2^k := Nat.add_le_add_left (Nat.mul_le_mul_left _ Nat.lt_two_pow_self) _
        _ = _ := (Nat.add_comm _ _).trans (congrArg (· + 2^a*a) (twoPow_add a k).symm)

private theorem sum_pair {α : Type} (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (congrArg ((f x + g x) + ·) ih).trans (fourAdd _ _ _ _)

private theorem sum_le {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ c, c ∈ xs → f c ≤ g c) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h _ (.head _)) (ih (fun c m => h c (.tail _ m)))

private theorem cells_eq_of_sum_eq {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ c, c ∈ xs → f c ≤ g c) (e : total f xs = total g xs) :
    ∀ c, c ∈ xs → f c = g c := by
  induction xs with
  | nil => intro c m; cases m
  | cons x xs ih =>
    have tailLe (c) (m : c ∈ xs) := h c (.tail x m)
    have h0 := h x (.head _)
    have ht := sum_le xs tailLe
    change f x + total f xs = g x + total g xs at e
    have nlt : ¬ (f x + total f xs < g x + total g xs) := fun lt =>
      Nat.lt_irrefl _ (e ▸ lt)
    have eq0 : f x = g x := (Nat.lt_or_eq_of_le h0).resolve_left
      (fun lt => nlt (Nat.add_lt_add_of_lt_of_le lt ht))
    have eqTail : total f xs = total g xs := (Nat.lt_or_eq_of_le ht).resolve_left
      (fun lt => nlt (Nat.add_lt_add_of_le_of_lt h0 lt))
    intro c m
    cases m with
    | head => exact eq0
    | tail _ m => exact ih tailLe eqTail c m

theorem gibbs (xs : List Cell) (h : total weight xs = total referenceWeight xs) :
    score false xs ≤ score true xs := by
  have all := sum_le xs (fun c _ => cell_bound c)
  rw [sum_pair, sum_pair, h] at all
  exact Nat.le_of_not_lt (fun lt => (Nat.not_lt_of_ge all)
    (Nat.add_lt_add_left lt (total referenceWeight xs)))

private theorem pow_strict {a b : Nat} (h : a < b) : 2^a < 2^b := by
  have jump : 2^a < 2^a + 2^a := Nat.lt_add_of_pos_right (Nat.two_pow_pos a)
  have twice : 2^a * 2 = 2^a + 2^a := congrArg (· + 2^a) (Nat.mul_one _)
  exact Nat.lt_of_lt_of_le (twice ▸ jump : 2^a < 2^a*2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem sum_eq_of_cells_eq {α : Type} {f g : α → Nat} (xs : List α)
    (eq : ∀ c, c ∈ xs → f c = g c) : total f xs = total g xs := by
  exact Nat.le_antisymm (sum_le xs (fun c m => Nat.le_of_eq (eq c m)))
    (sum_le xs (fun c m => Nat.le_of_eq (eq c m).symm))

/-- Equality for normalized supported multiplicities holds precisely when every
final count equals the corresponding reference count. -/
theorem gibbs_equality (xs : List Cell) (h : total weight xs = total referenceWeight xs) :
    score false xs = score true xs ↔ ∀ c, c ∈ xs → weight c = referenceWeight c := by
  constructor
  · intro same
    have eqSum : total (fun c => weight c + term false c) xs =
        total (fun c => referenceWeight c + term true c) xs :=
      (sum_pair _ _ xs).trans ((congrArg (· + score false xs) h).trans
        ((congrArg (total referenceWeight xs + ·) same).trans (sum_pair _ _ xs).symm))
    have tangentEq := cells_eq_of_sum_eq xs (fun c _ => cell_bound c) eqSum
    apply cells_eq_of_sum_eq xs _ h
    intro c inXs
    cases c with
    | absent y => exact Nat.zero_le _
    | live a b =>
      have noDown : ¬ b < a := fun hab =>
        Nat.lt_irrefl _ ((tangentEq _ inXs) ▸ strict_term a b hab)
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt noDown)
  · intro same
    apply sum_eq_of_cells_eq xs
    intro c inXs
    cases c with
    | absent y => rfl
    | live a b =>
      have hw : 2^a = 2^b := same _ inXs
      cases Nat.lt_trichotomy a b with
      | inl lt => exact False.elim (Nat.lt_irrefl _ (hw ▸ pow_strict lt))
      | inr rest =>
        cases rest with
        | inl he => cases he; rfl
        | inr lt => exact False.elim (Nat.lt_irrefl _ (hw.symm ▸ pow_strict lt))


private theorem total_tensor_row (f : Cell → Nat)
    (mul : ∀ x y, f (tensor x y) = f x * f y) (c : Cell) (row : List Cell) :
    total f (row.map (tensor c)) = f c * total f row := by
  induction row with
  | nil => rfl
  | cons d ds ih =>
    change f (tensor c d) + total f (ds.map (tensor c)) = _
    rw [mul, ih]
    exact (Nat.mul_add _ _ _).symm

theorem flattened_mass (f : Cell → Nat)
    (mul : ∀ x y, f (tensor x y) = f x * f y) (k : Nat)
    (xs : List Branch) (rows : RowsAt f k xs) :
    total f (flatten xs) = total (fun b : Branch => f b.1) xs * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons p xs ih =>
    obtain ⟨c,row⟩ := p
    change total f (row.map (tensor c) ++ flatten xs) = _
    rw [total_append, total_tensor_row f mul, rows.1, ih rows.2]
    exact (mulSum _ _ _).symm

/-- Both joint tables have the product mass when both marginal and conditional
laws have their stated common totals. A probability law uses m,k > 0. -/
theorem joint_normalization (m k : Nat) (xs : List Branch)
    (hq : total (fun b : Branch => weight b.1) xs = m)
    (hp : total (fun b : Branch => referenceWeight b.1) xs = m)
    (rq : RowsAt weight k xs) (rp : RowsAt referenceWeight k xs) :
    total weight (flatten xs) = m*k ∧ total referenceWeight (flatten xs) = m*k :=
  ⟨(flattened_mass weight weight_tensor k xs rq).trans (congrArg (· * k) hq),
   (flattened_mass referenceWeight referenceWeight_tensor k xs rp).trans (congrArg (· * k) hp)⟩

/-- Unit bit calibration, a deterministic outcome against a fair reference. -/
theorem one_bit :
    let sample := [Cell.live 1 0, Cell.absent (some 0)]
    total weight sample = 2 ∧ total referenceWeight sample = 2 ∧
    score true sample = 2 ∧ score false sample = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

/- Audit computational definitions as well as their laws. -/
#print axioms mulSum
#print axioms fourAdd
#print axioms scaledSplit
#print axioms twoPow_add
#print axioms Cell
#print axioms weight
#print axioms referenceWeight
#print axioms bits
#print axioms term
#print axioms total
#print axioms score
#print axioms refProduct
#print axioms tensor
#print axioms weight_tensor
#print axioms referenceWeight_tensor
#print axioms term_tensor
#print axioms total_append
#print axioms row_chain
#print axioms Branch
#print axioms flatten
#print axioms RowsAt
#print axioms RowsOfMass
#print axioms chain
#print axioms binary_point_score
#print axioms strict_term
#print axioms cell_bound
#print axioms sum_pair
#print axioms sum_le
#print axioms cells_eq_of_sum_eq
#print axioms gibbs
#print axioms pow_strict
#print axioms sum_eq_of_cells_eq
#print axioms gibbs_equality
#print axioms total_tensor_row
#print axioms flattened_mass
#print axioms joint_normalization
#print axioms one_bit

end Edition.Entropy

