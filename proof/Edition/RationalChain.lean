import Edition.RationalGibbs

/-! Finite rational marginal/conditional factorization on the actual integer
likelihood carrier. The lists specify the atom enumerations on both axes. -/
namespace Edition.RationalChain
open Edition.Arithmetic Edition.Optimization
universe u v
variable {X : Type u} {Y : Type v}

def grid (xs : List X) (ys : List Y) : List (X × Y) :=
  match xs with
  | [] => []
  | i :: tail => ys.map (fun j => (i,j)) ++ grid tail ys

def joint (a : X → Nat) (r : X → Y → Nat) (ij : X × Y) : Nat :=
  a ij.1 * r ij.1 ij.2

def RowTotal (xs : List X) (ys : List Y) (r : X → Y → Nat) (k : Nat) : Prop :=
  ∀ i, i ∈ xs → sumMass ys (r i) = k

private theorem add_dist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem pow_mul (a b c : Nat) : (a^b)^c = a^(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.pow_succ, ih, Nat.mul_succ, power_add]

private theorem pow_swap (a b c : Nat) : (a^b)^c = (a^c)^b := by
  rw [pow_mul, pow_mul, Nat.mul_comm b c]

private theorem left_swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

private theorem sum_append (xs ys : List X) (f : X → Nat) :
    sumMass (xs ++ ys) f = sumMass xs f + sumMass ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change f x + sumMass (xs ++ ys) f = (f x + sumMass xs f) + sumMass ys f
    rw [ih, Nat.add_assoc]

private theorem prod_append (xs ys : List X) (q p : X → Nat) :
    weightProduct (xs ++ ys) q p = weightProduct xs q p * weightProduct ys q p := by
  induction xs with
  | nil => exact (Nat.one_mul _).symm
  | cons x xs ih =>
    change p x ^ q x * weightProduct (xs ++ ys) q p =
      (p x ^ q x * weightProduct xs q p) * weightProduct ys q p
    rw [ih, mul_assoc]

private theorem sum_relabel (xs : List X) (g : X → Y) (a : Y → Nat) :
    sumMass (xs.map g) a = sumMass xs (fun x => a (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (a (g x) + ·) ih

private theorem product_relabel (xs : List X) (g : X → Y) (q p : Y → Nat) :
    weightProduct (xs.map g) q p = weightProduct xs (fun x => q (g x)) (fun x => p (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (p (g x) ^ q (g x) * ·) ih

theorem relabel_cost (xs : List X) (g : X → Y) (q p : Y → Nat) :
    cost (xs.map g) q p = cost xs (fun x => q (g x)) (fun x => p (g x)) := by
  dsimp only [cost]
  rw [sum_relabel, sum_relabel, product_relabel, product_relabel]

theorem joint_total (xs : List X) (ys : List Y) (a : X → Nat) (r : X → Y → Nat)
    (k : Nat) (rows : RowTotal xs ys r k) :
    sumMass (grid xs ys) (joint a r) = sumMass xs a * k := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons i xs ih =>
    rw [grid, sum_append, sum_relabel, ih (fun x hx => rows x (.tail _ hx))]
    change sumMass ys (fun j => a i * r i j) + sumMass xs a * k = (a i + sumMass xs a) * k
    rw [mass_rescale, rows i (.head _), add_dist]

/-- Factor the mixed-power product itself without logarithm identities or
positivity. Cell zeros and zero exponents use Lean's natural powers. -/
theorem joint_product (xs : List X) (ys : List Y) (q p : X → Nat) (r s : X → Y → Nat)
    (k : Nat) (hr : RowTotal xs ys r k) :
    weightProduct (grid xs ys) (joint q r) (joint p s) =
      (weightProduct xs q p)^k * weightProduct xs q (fun i => weightProduct ys (r i) (s i)) := by
  induction xs with
  | nil => change 1 = 1^k * 1; rw [Nat.one_pow]
  | cons i xs ih =>
    rw [grid, prod_append, product_relabel, ih (fun j hj => hr j (.tail _ hj))]
    change weightProduct ys (fun j => q i * r i j) (fun j => p i * s i j) * _ =
      (p i ^ q i * weightProduct xs q p)^k *
      ((weightProduct ys (r i) (s i))^(q i) * weightProduct xs q (fun j => weightProduct ys (r j) (s j)))
    rw [weight_rescale, product_rescale, hr i (.head _), product_power, pow_swap (p i) k (q i),
      product_power, shuffle]

private def coordinate (xs : List X) (q p : X → Nat) (normalizer : Nat) :=
  weightProduct xs q p * normalizer ^ sumMass xs q

private theorem row_coordinates (xs : List X) (ys : List Y) (q : X → Nat)
    (r s : X → Y → Nat) (k l : Nat) (hr : RowTotal xs ys r k) :
    weightProduct xs q (fun i => coordinate ys (r i) (s i) l) =
    (l^k)^(sumMass xs q) * weightProduct xs q (fun i => weightProduct ys (r i) (s i)) := by
  have h (i : X) (hi : i ∈ xs) : coordinate ys (r i) (s i) l =
      l^k * weightProduct ys (r i) (s i) := by
    unfold coordinate
    rw [hr i hi, Nat.mul_comm]
  exact (list_product_congr xs q _ _ h).trans (product_rescale _ _ _ _)

private theorem coordinate_chain (xs : List X) (ys : List Y) (q p : X → Nat)
    (r s : X → Y → Nat) (k l m : Nat) (hr : RowTotal xs ys r k) :
    coordinate (grid xs ys) (joint q r) (joint p s) (m*l) =
      (coordinate xs q p m)^k * weightProduct xs q (fun i => coordinate ys (r i) (s i) l) := by
  rw [row_coordinates xs ys q r s k l hr]
  unfold coordinate
  rw [joint_total xs ys q r k hr, joint_product xs ys q p r s k hr, product_power, product_power,
    pow_mul m, pow_mul l, Nat.mul_comm k (sumMass xs q)]
  rw [Nat.mul_comm (l ^ (sumMass xs q * k)) (weightProduct xs q _), shuffle]

def rowFactor (xs : List X) (ys : List Y) (q : X → Nat) (r s : X → Y → Nat) : Ratio :=
  ⟨weightProduct xs q (fun i => (cost ys (r i) (s i)).numerator),
   weightProduct xs q (fun i => (cost ys (r i) (s i)).denominator)⟩

private theorem ratio_ext {a b : Ratio} (h : a.numerator = b.numerator)
    (g : a.denominator = b.denominator) : a = b := by cases a; cases b; cases h; cases g; rfl

/-- Literal equality of both unreduced likelihood coordinates. Final rows
have common integer total k, reference rows have their own common total l.
The marginal count totals may also differ. -/
theorem chain (xs : List X) (ys : List Y) (q p : X → Nat) (r s : X → Y → Nat)
    (k l : Nat) (hr : RowTotal xs ys r k) (hs : RowTotal xs ys s l) :
    cost (grid xs ys) (joint q r) (joint p s) =
    ((cost xs q p).power k).times (rowFactor xs ys q r s) := by
  apply ratio_ext
  · change coordinate (grid xs ys) (joint q r) (joint q r) (sumMass (grid xs ys) (joint p s)) =
      (coordinate xs q q (sumMass xs p))^k *
        weightProduct xs q (fun i => coordinate ys (r i) (r i) (sumMass ys (s i)))
    rw [joint_total xs ys p s l hs, coordinate_chain xs ys q q r r k l _ hr]
    exact congrArg (_ * ·) (list_product_congr xs q _ _
      (fun i hi => congrArg (coordinate ys (r i) (r i)) (hs i hi).symm))
  · change coordinate (grid xs ys) (joint q r) (joint p s) (sumMass (grid xs ys) (joint q r)) =
      (coordinate xs q p (sumMass xs q))^k *
        weightProduct xs q (fun i => coordinate ys (r i) (s i) (sumMass ys (r i)))
    rw [joint_total xs ys q r k hr, coordinate_chain xs ys q p r s k k _ hr]
    exact congrArg (_ * ·) (list_product_congr xs q _ _
      (fun i hi => congrArg (coordinate ys (r i) (s i)) (hr i hi).symm))


private theorem mul_positive {a b : Nat} : 0 < a*b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    constructor
    · cases a with
      | zero => rw [Nat.zero_mul] at h; exact False.elim (Nat.lt_irrefl _ h)
      | succ n => exact Nat.zero_lt_succ _
    · cases b with
      | zero => exact False.elim (Nat.lt_irrefl _ h)
      | succ n => exact Nat.zero_lt_succ _
  · exact fun ⟨ha,hb⟩ => Nat.mul_pos ha hb

private theorem power_positive {a k : Nat} (hk : 0 < k) : 0 < a^k ↔ 0 < a := by
  constructor
  · intro h
    cases a with
    | zero => rw [Nat.zero_pow hk] at h; exact False.elim (Nat.lt_irrefl _ h)
    | succ n => exact Nat.zero_lt_succ _
  · exact Nat.pow_pos

/-- A missing conditional reference atom matters exactly on rows with
positive final marginal count. This is equivalent to domination on every
joint atom of the named product enumeration. -/
theorem joint_supported_iff (xs : List X) (ys : List Y) (q p : X → Nat) (r s : X → Y → Nat)
    (k l : Nat) (hr : RowTotal xs ys r k) (hs : RowTotal xs ys s l)
    (hq : 0 < sumMass xs q) (hk : 0 < k) :
    Supported (grid xs ys) (joint q r) (joint p s) ↔
      Supported xs q p ∧ ∀ i, i ∈ xs → 0 < q i → Supported ys (r i) (s i) := by
  have positive : 0 < sumMass (grid xs ys) (joint q r) := by
    rw [joint_total xs ys q r k hr]; exact Nat.mul_pos hq hk
  refine (cost_finite_iff _ _ _ positive).symm.trans ?_
  rw [chain xs ys q p r s k l hr hs]
  change 0 < (cost xs q p).denominator^k * weightProduct xs q (fun i => (cost ys (r i) (s i)).denominator) ↔ _
  have fin (i : X) (hi : i ∈ xs) := cost_finite_iff ys (r i) (s i) ((hr i hi).symm ▸ hk)
  constructor
  · intro h
    have pair := mul_positive.mp h
    have row := (product_positive_iff _ _ _).mp pair.2
    exact ⟨(cost_finite_iff _ _ _ hq).mp ((power_positive hk).mp pair.1),
      fun i hi hq' => (fin i hi).mp (row i hi hq')⟩
  · rintro ⟨hm, hrows⟩
    exact Nat.mul_pos (Nat.pow_pos ((cost_finite_iff _ _ _ hq).mpr hm))
      ((product_positive_iff _ _ _).mpr (fun i hi hqi => (fin i hi).mpr (hrows i hi hqi)))

private theorem product_mono (xs : List X) (q a b : X → Nat)
    (h : ∀ i, i ∈ xs → a i ≤ b i) : weightProduct xs q a ≤ weightProduct xs q b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h i (.head _)) _))
      (Nat.mul_le_mul_left _ (ih (fun j hj => h j (.tail _ hj))))

theorem row_correction_nonnegative (xs : List X) (ys : List Y) (q : X → Nat)
    (r s : X → Y → Nat) (k l : Nat) (hr : RowTotal xs ys r k) (hs : RowTotal xs ys s l)
    (hk : 0 < k) (hl : 0 < l) :
    (rowFactor xs ys q r s).denominator ≤ (rowFactor xs ys q r s).numerator :=
  product_mono xs q _ _ (fun i hi =>
    RationalGibbs.cost_nonneg ys (r i) (s i) ((hr i hi).symm ▸ hk) ((hs i hi).symm ▸ hl))

private theorem correction_increases (a b : Ratio) (h : b.denominator ≤ b.numerator) :
    a.below (a.times b) := by
  change a.numerator*(a.denominator*b.denominator) ≤ (a.numerator*b.numerator)*a.denominator
  rw [mul_assoc, Nat.mul_comm b.numerator a.denominator]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

/-- Coarse-graining by forgetting the second label cannot increase KL.
Both sides use the joint candidate total; the marginal likelihood code is
therefore raised to k. The inequality is meaningful as finite KL when
joint_supported_iff's condition holds. -/
theorem marginal_data_processing (xs : List X) (ys : List Y) (q p : X → Nat) (r s : X → Y → Nat)
    (k l : Nat) (hr : RowTotal xs ys r k) (hs : RowTotal xs ys s l)
    (hk : 0 < k) (hl : 0 < l) :
    ((cost xs q p).power k).below (cost (grid xs ys) (joint q r) (joint p s)) := by
  rw [chain xs ys q p r s k l hr hs]
  exact correction_increases _ _ (row_correction_nonnegative xs ys q r s k l hr hs hk hl)

/-- Count-product common denominator, with an explicit cofactor for each
listed row. No divisor selection or decision about real equality enters. -/
def denominator (xs : List X) (mass : X → Nat) : Nat :=
  match xs with
  | [] => 1
  | i :: tail => mass i * denominator tail mass

def cofactor [DecidableEq X] (xs : List X) (mass : X → Nat) (i : X) : Nat :=
  match xs with
  | [] => 1
  | j :: tail => if i = j then denominator tail mass else mass j * cofactor tail mass i

theorem denominator_factor [DecidableEq X] (xs : List X) (mass : X → Nat) (i : X) (hi : i ∈ xs) :
    denominator xs mass = mass i * cofactor xs mass i := by
  induction xs with
  | nil => exact nomatch hi
  | cons j xs ih =>
    by_cases eq : i = j
    · cases eq; change mass i * denominator xs mass = mass i * (if i = i then _ else _)
      rw [ite_eq_left (Eq.refl i)]
    · change mass j * denominator xs mass = mass i * (if i = j then _ else mass j * cofactor xs mass i)
      rw [ite_eq_right eq]
      have hmem : i ∈ xs := by cases hi with
                                | head => exact False.elim (eq rfl)
                                | tail _ h => exact h
      change mass j * denominator xs mass = _
      rw [ih hmem, left_swap]

private theorem denominator_pos (xs : List X) (mass : X → Nat)
    (h : ∀ i, i ∈ xs → 0 < mass i) : 0 < denominator xs mass := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons i xs ih => exact Nat.mul_pos (h i (.head _)) (ih (fun j hj => h j (.tail _ hj)))

def commonRows [DecidableEq X] (xs : List X) (ys : List Y) (r : X → Y → Nat) (i : X) (j : Y) : Nat :=
  cofactor xs (fun a => sumMass ys (r a)) i * r i j

/-- Construction of a common positive row denominator while preserving
every normalized rational row. Rows can have different original totals. -/
theorem common_rows_represent [DecidableEq X] (xs : List X) (ys : List Y) (r : X → Y → Nat)
    (positive : ∀ i, i ∈ xs → 0 < sumMass ys (r i)) :
    let k := denominator xs (fun i => sumMass ys (r i))
    0 < k ∧ RowTotal xs ys (commonRows xs ys r) k ∧
      ∀ i, i ∈ xs → sameLaw ys (r i) (commonRows xs ys r i) := by
  let m := fun i => sumMass ys (r i)
  have hd := denominator_pos xs m positive
  have ht (i : X) (hi : i ∈ xs) :
      sumMass ys (commonRows xs ys r i) = denominator xs m := by
    unfold commonRows
    rw [mass_rescale, denominator_factor xs m i hi]
    exact Nat.mul_comm _ _
  refine ⟨hd, ht, ?_⟩
  intro i hi
  refine ⟨positive i hi, (ht i hi).symm ▸ hd, ?_⟩
  intro j _
  change sumMass ys (commonRows xs ys r i) * r i j = m i * (cofactor xs m i * r i j)
  rw [ht i hi, denominator_factor xs m i hi, mul_assoc]


/-- Read the marginal from a supplied joint count table. -/
def marginal (ys : List Y) (table : X × Y → Nat) (i : X) : Nat :=
  sumMass ys (fun j => table (i,j))

/-- A zero-mass row receives the explicit all-ones conditional. Its
entries vanish after multiplication by the corresponding marginal. -/
def rawRow (ys : List Y) (table : X × Y → Nat) (i : X) (j : Y) : Nat :=
  if marginal ys table i = 0 then 1 else table (i,j)

private theorem listed_zero_of_sum_zero (ys : List Y) (f : Y → Nat) (h : sumMass ys f = 0)
    (j : Y) (hj : j ∈ ys) : f j = 0 := by
  induction ys with
  | nil => exact nomatch hj
  | cons i ys ih =>
    change f i + sumMass ys f = 0 at h
    have ht := Nat.eq_zero_of_add_eq_zero_left h
    have hh := Nat.eq_zero_of_add_eq_zero_right h
    cases hj with
    | head => exact hh
    | tail _ hj => exact ih ht hj

private theorem sum_congr (xs : List X) (f g : X → Nat) (eq : ∀ i, i ∈ xs → f i = g i) :
    sumMass xs f = sumMass xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i + sumMass xs f = g i + sumMass xs g
    rw [eq i (.head _), ih (fun j hj => eq j (.tail _ hj))]

private theorem raw_total (ys : List Y) (table : X × Y → Nat) (i : X) :
    sumMass ys (rawRow ys table i) =
      if marginal ys table i = 0 then ys.length else marginal ys table i := by
  by_cases h : marginal ys table i = 0
  · rw [ite_eq_left h, ← counting_reference_total ys]
    exact sum_congr _ _ _ (fun _ _ => ite_eq_left h)
  · rw [ite_eq_right h]
    exact sum_congr _ _ _ (fun _ _ => ite_eq_right h)

theorem total_from_marginal (xs : List X) (ys : List Y) (table : X × Y → Nat) :
    sumMass (grid xs ys) table = sumMass xs (marginal ys table) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [grid, sum_append, sum_relabel, ih]
    rfl

/-- Disintegrate *any* finite joint count table, including entirely zero
rows, and recover the input multiplied by one global positive integer.
No initially supplied factorization of the joint is needed. -/
theorem disintegrate [DecidableEq X] (xs : List X) (ys : List Y) (table : X × Y → Nat)
    (hy : 0 < ys.length) :
    let rows := rawRow ys table
    let k := denominator xs (fun i => sumMass ys (rows i))
    let conditionals := commonRows xs ys rows
    0 < k ∧ RowTotal xs ys conditionals k ∧
      ∀ i, i ∈ xs → ∀ j, j ∈ ys →
        joint (marginal ys table) conditionals (i,j) = k * table (i,j) := by
  let rows := rawRow ys table
  let d := fun i => sumMass ys (rows i)
  have hpos (i : X) (_ : i ∈ xs) : 0 < d i := by
    change 0 < sumMass ys (rawRow ys table i)
    rw [raw_total]
    by_cases h : marginal ys table i = 0
    · rw [ite_eq_left h]; exact hy
    · rw [ite_eq_right h]; exact Nat.pos_of_ne_zero h
  have rep := common_rows_represent xs ys rows hpos
  refine ⟨rep.1, rep.2.1, ?_⟩
  intro i hi j hj
  change marginal ys table i * (cofactor xs d i * rawRow ys table i j) =
    denominator xs d * table (i,j)
  by_cases h : marginal ys table i = 0
  · have hz := listed_zero_of_sum_zero ys (fun j => table (i,j)) h j hj
    rw [h, Nat.zero_mul, hz, Nat.mul_zero]
  · have he : d i = marginal ys table i :=
      (raw_total ys table i).trans (ite_eq_right h)
    rw [show rawRow ys table i j = table (i,j) from ite_eq_right h,
      denominator_factor xs d i hi, he, mul_assoc]


private theorem all_append (xs ys : List X) (T : X → Prop)
    (hx : ∀ x, x ∈ xs → T x) (hy : ∀ x, x ∈ ys → T x) :
    ∀ x, x ∈ xs ++ ys → T x := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    intro x h
    cases h with
    | head => exact hx a (.head _)
    | tail _ h => exact ih (fun j hj => hx j (.tail _ hj)) x h

private theorem all_map (xs : List X) (g : X → Y) (T : Y → Prop)
    (h : ∀ x, x ∈ xs → T (g x)) : ∀ y, y ∈ xs.map g → T y := by
  induction xs with
  | nil => intro _ hv; exact nomatch hv
  | cons i xs ih =>
    intro y hv
    cases hv with
    | head => exact h i (.head _)
    | tail _ hj => exact ih (fun j h' => h j (.tail _ h')) y hj

private theorem all_grid (xs : List X) (ys : List Y) (T : X × Y → Prop)
    (h : ∀ x, x ∈ xs → ∀ y, y ∈ ys → T (x,y)) : ∀ z, z ∈ grid xs ys → T z := by
  induction xs with
  | nil => intro _ hv; exact nomatch hv
  | cons i xs ih =>
    exact all_append _ _ _ (all_map ys (fun j => (i,j)) T (h i (.head _)))
      (ih (fun j hj => h j (.tail _ hj)))

private theorem product_congr (xs : List X) (q r p s : X → Nat)
    (hq : ∀ i, i ∈ xs → q i = r i) (hp : ∀ i, i ∈ xs → p i = s i) :
    weightProduct xs q p = weightProduct xs r s := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change p i ^ q i * weightProduct xs q p = s i ^ r i * weightProduct xs r s
    rw [hq i (.head _), hp i (.head _), ih (fun j hj => hq j (.tail _ hj))
      (fun j hj => hp j (.tail _ hj))]

private theorem cost_congr (xs : List X) (q r p s : X → Nat)
    (hq : ∀ i, i ∈ xs → q i = r i) (hp : ∀ i, i ∈ xs → p i = s i) :
    cost xs q p = cost xs r s := by
  dsimp only [cost]
  rw [sum_congr xs q r hq, sum_congr xs p s hp, product_congr xs q r q r hq hq,
    product_congr xs q r p s hq hp]

private theorem inflate_right_iff (a b : Ratio) (m : Nat) (hm : 0 < m) :
    a.below (b.inflate m) ↔ a.below b := by
  change a.numerator*(m*b.denominator) ≤ (m*b.numerator)*a.denominator ↔ _
  rw [left_swap, mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hm, Nat.mul_le_mul_left _⟩

private theorem scaled_reference (xs : List X) (q p : X → Nat) (m : Nat) :
    cost xs q (fun i => m*p i) = (cost xs q p).inflate (m^(sumMass xs q)) :=
  ratio_ext (reference_rescale_coordinates xs q p m).1 (reference_rescale_coordinates xs q p m).2

/-- Marginal data processing directly on two unmodified input tables.
The two normalization totals of the original tables may differ. For the
finite KL interpretation supply positive totals and joint domination. -/
theorem table_data_processing [DecidableEq X] (xs : List X) (ys : List Y)
    (a b : X × Y → Nat) (hy : 0 < ys.length) :
    (cost xs (marginal ys a) (marginal ys b)).below (cost (grid xs ys) a b) := by
  let q := marginal ys a
  let p := marginal ys b
  let ra := rawRow ys a
  let rb := rawRow ys b
  let k := denominator xs (fun i => sumMass ys (ra i))
  let l := denominator xs (fun i => sumMass ys (rb i))
  let r := commonRows xs ys ra
  let s := commonRows xs ys rb
  obtain ⟨hk, hr, heq⟩ := disintegrate xs ys a hy
  obtain ⟨hl, hs, hep⟩ := disintegrate xs ys b hy
  have h := marginal_data_processing xs ys q p r s k l hr hs hk hl
  have hj : cost (grid xs ys) (joint q r) (joint p s) =
      cost (grid xs ys) (fun ij => k*a ij) (fun ij => l*b ij) :=
    cost_congr _ _ _ _ _ (all_grid xs ys _ heq) (all_grid xs ys _ hep)
  rw [hj, scaled_reference] at h
  have h' := (inflate_right_iff _ _ _ (Nat.pow_pos hl)).mp h
  rw [candidate_rescale_coordinates] at h'
  have h'' := (inflate_right_iff _ _ _ (Nat.pow_pos (Nat.pow_pos hk))).mp h'
  cases hk' : k with
  | zero => change 0 < k at hk; rw [hk'] at hk; exact False.elim (Nat.lt_irrefl _ hk)
  | succ n =>
    rw [hk'] at h''
    exact (powered_below_iff _ _ n).mp h''


private theorem zero_sum (xs : List X) : sumMass xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change 0 + sumMass xs (fun _ => 0) = 0; rw [ih]

private theorem one_product (xs : List X) : denominator xs (fun _ => 1) = 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change 1 * denominator xs (fun _ => 1) = 1; rw [ih]

private theorem sum_plus (xs : List X) (a b : X → Nat) :
    sumMass xs (fun i => a i + b i) = sumMass xs a + sumMass xs b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (a i+b i)+sumMass xs (fun j => a j+b j) = (a i+sumMass xs a)+(b i+sumMass xs b)
    rw [ih, Nat.add_assoc, Nat.add_left_comm (b i), ← Nat.add_assoc]

private theorem prod_times (xs : List X) (a b : X → Nat) :
    denominator xs (fun i => a i * b i) = denominator xs a * denominator xs b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (a i*b i)*denominator xs (fun j => a j*b j) =
      (a i*denominator xs a)*(b i*denominator xs b)
    rw [ih, shuffle]

private theorem sum_matrix (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    sumMass xs (fun i => sumMass ys (f i)) =
    sumMass ys (fun j => sumMass xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (zero_sum _).symm
  | cons i xs ih =>
    change sumMass ys (f i) + sumMass xs _ = sumMass ys (fun j => f i j + sumMass xs _)
    rw [ih, sum_plus]

private theorem prod_matrix (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    denominator xs (fun i => denominator ys (f i)) =
    denominator ys (fun j => denominator xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (one_product _).symm
  | cons i xs ih =>
    change denominator ys (f i) * denominator xs _ = denominator ys (fun j => f i j * denominator xs _)
    rw [ih, prod_times]

private theorem product_as_prod (xs : List X) (q p : X → Nat) :
    weightProduct xs q p = denominator xs (fun i => p i ^ q i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (p i ^ q i * ·) ih

private theorem prod_grid (xs : List X) (ys : List Y) (q p : X × Y → Nat) :
    weightProduct (grid xs ys) q p =
      denominator xs (fun i => denominator ys (fun j => p (i,j) ^ q (i,j))) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [grid, prod_append, product_relabel, product_as_prod ys, ih]; rfl

def transpose (a : X × Y → Nat) (z : Y × X) : Nat := a (z.2,z.1)

theorem transpose_cost (xs : List X) (ys : List Y) (q p : X × Y → Nat) :
    cost (grid xs ys) q p = cost (grid ys xs) (transpose q) (transpose p) := by
  have total (a : X × Y → Nat) : sumMass (grid xs ys) a = sumMass (grid ys xs) (transpose a) := by
    rw [total_from_marginal, total_from_marginal]
    exact sum_matrix xs ys (fun i j => a (i,j))
  have prod' (a b : X × Y → Nat) : weightProduct (grid xs ys) a b =
      weightProduct (grid ys xs) (transpose a) (transpose b) := by
    rw [prod_grid, prod_grid]
    exact prod_matrix xs ys (fun i j => b (i,j)^a (i,j))
  dsimp only [cost]
  rw [total q, total p, prod' q q, prod' q p]

/-- The image of a marginal count table through a conditional kernel.
The output total is the input total multiplied by the kernel row total. -/
def output (xs : List X) (q : X → Nat) (kernel : X → Y → Nat) (j : Y) : Nat :=
  sumMass xs (fun i => q i * kernel i j)

theorem output_total (xs : List X) (ys : List Y) (q : X → Nat) (r : X → Y → Nat)
    (k : Nat) (hr : RowTotal xs ys r k) : sumMass ys (output xs q r) = sumMass xs q * k := by
  have ht := (total_from_marginal ys xs (transpose (joint q r))).symm
  change sumMass ys (output xs q r) = sumMass (grid ys xs) (transpose (joint q r)) at ht
  refine ht.trans ?_
  rw [total_from_marginal]
  have hi := (sum_matrix xs ys (fun i j => q i * r i j)).symm
  exact hi.trans ((total_from_marginal xs ys (joint q r)).symm.trans (joint_total xs ys q r k hr))

/-- Finite rational Markov data processing for the same kernel acting
on both input distributions. Power k converts the original input code
to the output observation count, since the output table has total N*k. -/
theorem channel_data_processing [DecidableEq Y] (xs : List X) (ys : List Y)
    (q p : X → Nat) (r : X → Y → Nat) (k : Nat) (hr : RowTotal xs ys r k)
    (hk : 0 < k) (hx : 0 < xs.length) :
    (cost ys (output xs q r) (output xs p r)).below ((cost xs q p).power k) := by
  have d := table_data_processing ys xs (transpose (joint q r)) (transpose (joint p r)) hx
  change (cost ys (output xs q r) (output xs p r)).below
    (cost (grid ys xs) (transpose (joint q r)) (transpose (joint p r))) at d
  rw [← transpose_cost, chain xs ys q p r r k k hr hr] at d
  let factor := (rowFactor xs ys q r r).denominator
  have hpos : 0 < factor :=
    (product_positive_iff _ _ _).mpr (fun i hi _ =>
      (cost_finite_iff ys (r i) (r i) ((hr i hi).symm ▸ hk)).mpr (fun _ _ h => h))
  have heq (a : Ratio) : a.times (rowFactor xs ys q r r) = a.inflate factor :=
    ratio_ext (Nat.mul_comm _ _) (Nat.mul_comm _ _)
  rw [heq] at d
  exact (inflate_right_iff _ _ _ hpos).mp d


private theorem pow_strict {a b n : Nat} (hab : a < b) (hn : 0 < n) : a^n < b^n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt hab) _))
      (Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hab)))

private theorem product_strict_at (xs : List X) (q a b : X → Nat)
    (h : ∀ i, i ∈ xs → a i ≤ b i) (positive : ∀ i, i ∈ xs → 0 < b i)
    (i : X) (hi : i ∈ xs) (active : 0 < q i) (strict : a i < b i) :
    weightProduct xs q a < weightProduct xs q b := by
  induction xs with
  | nil => exact nomatch hi
  | cons j xs ih =>
    have hh := fun i h' => h i (.tail _ h')
    have ht := fun i h' => positive i (.tail _ h')
    cases hi with
    | head =>
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (product_mono xs q a b hh))
        (Nat.mul_lt_mul_of_pos_right (pow_strict strict active)
          ((product_positive_iff xs q b).mpr (fun z hz _ => ht z hz)))
    | tail _ hi =>
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h j (.head _)) _))
        (Nat.mul_lt_mul_of_pos_left (ih hh ht hi) (Nat.pow_pos (positive j (.head _))))

private theorem product_eq_active (xs : List X) (q a b : X → Nat)
    (agree : ∀ i, i ∈ xs → 0 < q i → a i = b i) : weightProduct xs q a = weightProduct xs q b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change a i ^ q i * weightProduct xs q a = b i ^ q i * weightProduct xs q b
    rw [ih (fun i hi => agree i (.tail _ hi))]
    cases e : q i with
    | zero => rfl
    | succ n => rw [agree i (.head _) (e ▸ Nat.zero_lt_succ n)]

private theorem numerator_positive (xs : List X) (q p : X → Nat) (hp : 0 < sumMass xs p) :
    0 < (cost xs q p).numerator :=
  Nat.mul_pos ((product_positive_iff xs q q).mpr (fun _ _ h => h)) (Nat.pow_pos hp)

private theorem row_equal_iff (xs : List X) (ys : List Y) (q : X → Nat)
    (r s : X → Y → Nat) (k l : Nat) (hr : RowTotal xs ys r k) (hs : RowTotal xs ys s l)
    (hk : 0 < k) (hl : 0 < l) :
    (rowFactor xs ys q r s).denominator = (rowFactor xs ys q r s).numerator ↔
      ∀ i, i ∈ xs → 0 < q i → sameLaw ys (r i) (s i) := by
  have pr i (hi : i ∈ xs) : 0 < sumMass ys (r i) := (hr i hi).symm ▸ hk
  have ps i (hi : i ∈ xs) : 0 < sumMass ys (s i) := (hs i hi).symm ▸ hl
  have eqrow i (hi : i ∈ xs) := RationalGibbs.cost_eq_one_iff ys (r i) (s i) (pr i hi) (ps i hi)
  let a := fun i => (cost ys (r i) (s i)).denominator
  let b := fun i => (cost ys (r i) (s i)).numerator
  have le i (hi : i ∈ xs) : a i ≤ b i := RationalGibbs.cost_nonneg ys (r i) (s i) (pr i hi) (ps i hi)
  have pos i (hi : i ∈ xs) : 0 < b i := numerator_positive ys (r i) (s i) (ps i hi)
  constructor
  · intro e i hi active
    have ab : a i = b i := by
      by_cases ok : a i = b i
      · exact ok
      · have lt := product_strict_at xs q a b le pos i hi active (Nat.lt_of_le_of_ne (le i hi) ok)
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq lt e.symm))
    refine ⟨pr i hi, ps i hi, ?_⟩
    intro j hj
    exact (Nat.mul_comm _ _).trans (((eqrow i hi).mp ab j hj).trans (Nat.mul_comm _ _))
  · intro h
    apply product_eq_active
    intro i hi active
    apply (eqrow i hi).mpr
    intro j hj
    exact (Nat.mul_comm _ _).trans (((h i hi active).2.2 j hj).trans (Nat.mul_comm _ _))

private theorem cancel_eq (a b : Ratio) (ha : 0 < a.numerator) (hd : a.finite) :
    (a.times b).equalValue a ↔ b.denominator = b.numerator := by
  change (a.numerator * b.numerator) * a.denominator =
    a.numerator * (a.denominator * b.denominator) ↔ _
  rw [mul_assoc, Nat.mul_comm b.numerator a.denominator]
  have cancel {u v k : Nat} (hk : 0 < k) (e : k*u = k*v) : u = v :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) hk)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) hk)
  exact ⟨fun eq => (cancel hd (cancel ha eq)).symm,
    fun eq => congrArg (fun t => a.numerator*(a.denominator*t)) eq.symm⟩

/-- Equality in the marginal contraction is equivalent to agreement of
normalized conditional laws on precisely the active rows. This includes
the case where the joint would otherwise have infinite cost. -/
theorem marginal_equality_iff (xs : List X) (ys : List Y) (q p : X → Nat)
    (r s : X → Y → Nat) (k l : Nat) (hr : RowTotal xs ys r k) (hs : RowTotal xs ys s l)
    (hk : 0 < k) (hl : 0 < l) (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p)
    (dom : Supported xs q p) :
    (cost (grid xs ys) (joint q r) (joint p s)).equalValue ((cost xs q p).power k) ↔
      ∀ i, i ∈ xs → 0 < q i → sameLaw ys (r i) (s i) := by
  rw [chain xs ys q p r s k l hr hs]
  exact (cancel_eq _ _ (Nat.pow_pos (numerator_positive xs q p hp))
    (Nat.pow_pos ((cost_finite_iff xs q p hq).mpr dom))).trans
    (row_equal_iff xs ys q r s k l hr hs hk hl)

end Edition.RationalChain

#print axioms Edition.RationalChain.grid
#print axioms Edition.RationalChain.joint
#print axioms Edition.RationalChain.RowTotal
#print axioms Edition.RationalChain.relabel_cost
#print axioms Edition.RationalChain.joint_total
#print axioms Edition.RationalChain.joint_product
#print axioms Edition.RationalChain.rowFactor
#print axioms Edition.RationalChain.chain
#print axioms Edition.RationalChain.joint_supported_iff
#print axioms Edition.RationalChain.row_correction_nonnegative
#print axioms Edition.RationalChain.marginal_data_processing
#print axioms Edition.RationalChain.denominator
#print axioms Edition.RationalChain.cofactor
#print axioms Edition.RationalChain.denominator_factor
#print axioms Edition.RationalChain.commonRows
#print axioms Edition.RationalChain.common_rows_represent
#print axioms Edition.RationalChain.marginal
#print axioms Edition.RationalChain.rawRow
#print axioms Edition.RationalChain.total_from_marginal
#print axioms Edition.RationalChain.disintegrate
#print axioms Edition.RationalChain.table_data_processing
#print axioms Edition.RationalChain.transpose
#print axioms Edition.RationalChain.transpose_cost
#print axioms Edition.RationalChain.output
#print axioms Edition.RationalChain.output_total
#print axioms Edition.RationalChain.channel_data_processing
#print axioms Edition.RationalChain.marginal_equality_iff
