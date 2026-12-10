import Edition.NatArithmetic

/-! Executable likelihood ratios for rational laws on one common finite grid.
A list supplies the atom enumeration. Counts on this list are the input data.
There are no real-number, division, quotient or classical imports. -/
namespace Edition.Optimization

universe u v
variable {X : Type u} {R : Type v}

open Edition.Arithmetic

theorem shuffle (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [mul_assoc, ← mul_assoc b c d, Nat.mul_comm b c, mul_assoc c b d, ← mul_assoc]

theorem power_add (a b c : Nat) : a^(b+c) = a^b * a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih =>
    rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ a c, mul_assoc]

private theorem power_mul (a b c : Nat) : (a^b)^c = a^(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.pow_succ, ih, Nat.mul_succ, power_add]

theorem product_power (a b n : Nat) : (a*b)^n = a^n * b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ a n, Nat.pow_succ b n, shuffle]

private theorem pow_strict {a b : Nat} (h : a < b) : ∀ n, a^(n+1) < b^(n+1) := by
  intro n
  rw [Nat.pow_succ, Nat.pow_succ]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt h) n))
    (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) h)))

private theorem pow_le_iff (a b n : Nat) : a^(n+1) ≤ b^(n+1) ↔ a ≤ b := by
  constructor
  · intro h
    cases Nat.lt_or_ge b a with
    | inl hh => exact False.elim ((Nat.not_lt_of_ge h) (pow_strict hh n))
    | inr hh => exact hh
  · intro h; exact Nat.pow_le_pow_left h _

def sumMass (xs : List X) (q : X → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: tail => q x + sumMass tail q

def weightProduct (xs : List X) (exponent base : X → Nat) : Nat :=
  match xs with
  | [] => 1
  | x :: tail => base x ^ exponent x * weightProduct tail exponent base

def weightedSum (xs : List X) (weight level : X → Nat) : Nat :=
  sumMass xs (fun i => weight i * level i)

def Supported (xs : List X) (q p : X → Nat) : Prop :=
  ∀ i, i ∈ xs → 0 < q i → 0 < p i

theorem product_positive_iff (xs : List X) (q p : X → Nat) :
    0 < weightProduct xs q p ↔ Supported xs q p := by
  induction xs with
  | nil =>
    constructor
    · intro _ i hi; exact nomatch hi
    · intro _; exact Nat.zero_lt_one
  | cons x xs ih =>
    constructor
    · intro hp i hi hq
      change 0 < p x ^ q x * weightProduct xs q p at hp
      cases hi with
      | head =>
        cases e : p x with
        | zero => rw [e, Nat.zero_pow hq, Nat.zero_mul] at hp; exact False.elim (Nat.lt_irrefl _ hp)
        | succ n => exact Nat.zero_lt_succ n
      | tail _ hi =>
        apply ih.mp _ i hi hq
        cases e : weightProduct xs q p with
        | zero => rw [e, Nat.mul_zero] at hp; exact False.elim (Nat.lt_irrefl _ hp)
        | succ n => exact Nat.zero_lt_succ n
    · intro hs
      have ht : Supported xs q p := fun i hi => hs i (List.Mem.tail _ hi)
      have hh : 0 < p x ^ q x := by
        cases e : q x with
        | zero => exact Nat.zero_lt_one
        | succ n => exact Nat.pow_pos (hs x (.head _) (e ▸ Nat.zero_lt_succ n))
      exact Nat.mul_pos hh (ih.mpr ht)

theorem weighted_power_network (xs : List X) (weight base level : X → Nat)
    (radix : Nat) (cells : ∀ i, i ∈ xs → 0 < weight i → base i = radix ^ level i) :
    weightProduct xs weight base = radix ^ weightedSum xs weight level := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun i hi => cells i (.tail _ hi))
    have head : base x ^ weight x = radix ^ (weight x * level x) := by
      cases e : weight x with
      | zero => rw [Nat.zero_mul]; rfl
      | succ n =>
        rw [cells x (.head _) (e ▸ Nat.zero_lt_succ n), power_mul, Nat.mul_comm]
    change base x ^ weight x * weightProduct xs weight base =
      radix ^ (weight x * level x + weightedSum xs weight level)
    rw [head, ht, power_add]

structure Ratio where
  numerator : Nat
  denominator : Nat

def Ratio.below (x y : Ratio) : Prop := x.numerator*y.denominator ≤ y.numerator*x.denominator
def Ratio.finite (x : Ratio) : Prop := 0 < x.denominator
def Ratio.power (x : Ratio) (n : Nat) : Ratio := ⟨x.numerator^n, x.denominator^n⟩

/-- exp(N D(q||p)) in unsimplified integer ratio coordinates. -/
def cost (xs : List X) (q p : X → Nat) : Ratio :=
  let n := sumMass xs q
  let m := sumMass xs p
  ⟨weightProduct xs q q * m^n, weightProduct xs q p * n^n⟩

/-- exp(N H(q)) on the same integer grid, including zero counts. -/
def shannon (xs : List X) (q : X → Nat) : Ratio :=
  let n := sumMass xs q
  ⟨n^n, weightProduct xs q q⟩

theorem cost_finite_iff (xs : List X) (q p : X → Nat) (nPos : 0 < sumMass xs q) :
    (cost xs q p).finite ↔ Supported xs q p := by
  change 0 < weightProduct xs q p * (sumMass xs q)^(sumMass xs q) ↔ _
  constructor
  · intro h
    apply (product_positive_iff xs q p).mp
    cases hg : weightProduct xs q p with
    | zero => rw [hg, Nat.zero_mul] at h; exact False.elim (Nat.lt_irrefl _ h)
    | succ n => exact Nat.zero_lt_succ n
  · intro h
    exact Nat.mul_pos ((product_positive_iff xs q p).mpr h) (Nat.pow_pos nPos)

theorem powered_below_iff (x y : Ratio) (n : Nat) :
    (x.power (n+1)).below (y.power (n+1)) ↔ x.below y := by
  unfold Ratio.below Ratio.power
  dsimp only
  rw [← product_power, ← product_power]
  exact pow_le_iff _ _ _

theorem powered_finite_iff (x : Ratio) (n : Nat) :
    (x.power (n+1)).finite ↔ x.finite := by
  change 0 < x.denominator^(n+1) ↔ 0 < x.denominator
  constructor
  · intro h
    cases hd : x.denominator with
    | zero => rw [hd, Nat.zero_pow (Nat.zero_lt_succ n)] at h; exact False.elim (Nat.lt_irrefl _ h)
    | succ k => exact Nat.zero_lt_succ k
  · exact Nat.pow_pos

def minAt {A : Type u} (f : A → Ratio) (C : A → Prop) (q : A) : Prop :=
  C q ∧ (f q).finite ∧ ∀ r, C r → (f r).finite → (f q).below (f r)

def FiniteOpt (xs : List X) (p : X → Nat) (C : (X → Nat) → Prop) (q : X → Nat) : Prop :=
  minAt (fun x => cost xs x p) C q

def CountingMax (xs : List X) (C : (X → Nat) → Prop) (q : X → Nat) : Prop :=
  C q ∧ ∀ r, C r → (shannon xs r).below (shannon xs q)

theorem min_power_iff {A : Type u} (f : A → Ratio) (C : A → Prop) (q : A) (n : Nat) :
    minAt (fun x => (f x).power (n+1)) C q ↔ minAt f C q := by
  constructor
  · rintro ⟨hq, hfin, hmin⟩
    exact ⟨hq, (powered_finite_iff _ _).mp hfin, fun r hr hf =>
      (powered_below_iff _ _ _).mp (hmin r hr ((powered_finite_iff _ _).mpr hf))⟩
  · rintro ⟨hq, hfin, hmin⟩
    exact ⟨hq, (powered_finite_iff _ _).mpr hfin, fun r hr hf =>
      (powered_below_iff _ _ _).mpr (hmin r hr ((powered_finite_iff _ _).mp hf))⟩


private theorem unit_product (xs : List X) (q : X → Nat) :
    weightProduct xs q (fun _ => 1) = 1 := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change 1 ^ q x * weightProduct tail q (fun _ => 1) = 1
    rw [Nat.one_pow, ih]

theorem counting_reference_total (xs : List X) :
    sumMass xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change 1 + sumMass tail (fun _ => 1) = tail.length + 1
    rw [ih, Nat.add_comm]

/-- Normalizing the all-ones reference on the named list gives the mass
1/length per listed atom. No uniform-reference law is assumed. -/
theorem counting_coordinates (xs : List X) (q : X → Nat) :
    cost xs q (fun _ => 1) =
      ⟨weightProduct xs q q * xs.length^(sumMass xs q), (sumMass xs q)^(sumMass xs q)⟩ := by
  dsimp only [cost]
  rw [counting_reference_total, unit_product, Nat.one_mul]

theorem counting_order (xs : List X) (q r : X → Nat) (n : Nat)
    (qn : sumMass xs q = n) (rn : sumMass xs r = n)
    (hn : 0 < n) (atoms : 0 < xs.length) :
    (cost xs q (fun _ => 1)).below (cost xs r (fun _ => 1)) ↔
      (shannon xs r).below (shannon xs q) := by
  rw [counting_coordinates, counting_coordinates]
  unfold Ratio.below shannon
  dsimp only
  rw [qn, rn]
  have hpos := Nat.pow_pos (n := n) hn
  have hposM := Nat.pow_pos (n := n) atoms
  constructor
  · intro h
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right
      (Nat.le_of_mul_le_mul_right h hpos) hposM)
  · intro h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left h hpos))

/-- Equality of the entire optimizer relation on a fixed-denominator grid,
with no decision procedure for the constraints and no selected optimizer. -/
theorem counting_opt_iff (xs : List X) (C : (X → Nat) → Prop) (q : X → Nat)
    (n : Nat) (law : ∀ x, C x → sumMass xs x = n)
    (hn : 0 < n) (atoms : 0 < xs.length) :
    FiniteOpt xs (fun _ => 1) C q ↔ CountingMax xs C q := by
  have fin (x : X → Nat) (hx : C x) : (cost xs x (fun _ => 1)).finite := by
    rw [counting_coordinates]
    change 0 < (sumMass xs x)^(sumMass xs x)
    rw [law x hx]
    exact Nat.pow_pos hn
  constructor
  · rintro ⟨hq, _, ho⟩
    exact ⟨hq, fun r hr => (counting_order xs q r n (law q hq) (law r hr) hn atoms).mp
      (ho r hr (fin r hr))⟩
  · rintro ⟨hq, ho⟩
    exact ⟨hq, fin q hq, fun r hr _ =>
      (counting_order xs q r n (law q hq) (law r hr) hn atoms).mpr (ho r hr)⟩

theorem finite_opt_on_face (xs : List X) (p : X → Nat) (C : (X → Nat) → Prop)
    (laws : ∀ x, C x → 0 < sumMass xs x) (q : X → Nat) :
    FiniteOpt xs p C q ↔ C q ∧ Supported xs q p ∧
      ∀ r, C r → Supported xs r p → (cost xs q p).below (cost xs r p) := by
  constructor
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, (cost_finite_iff xs q p (laws q hq)).mp hf, fun r hr h =>
      ho r hr ((cost_finite_iff xs r p (laws r hr)).mpr h)⟩
  · rintro ⟨hq, hd, ho⟩
    exact ⟨hq, (cost_finite_iff xs q p (laws q hq)).mpr hd, fun r hr h =>
      ho r hr ((cost_finite_iff xs r p (laws r hr)).mp h)⟩

/-- The second optimization uses the very same first-stage candidate as
reference. The reference label and both constraints remain visible. -/
def Path {A : Type u} (f : A → A → Ratio) (allowed : R → Prop) (refs : R → A)
    (initial retained fresh : A → Prop) (label : R) (mid final : A) : Prop :=
  allowed label ∧ minAt (fun x => f x (refs label)) initial mid ∧
    minAt (fun x => f x mid) (fun x => retained x ∧ fresh x) final

theorem paths_power_iff (xs : List X) (allowed : R → Prop) (refs : R → X → Nat)
    (initial retained fresh : (X → Nat) → Prop) (label : R) (mid final : X → Nat)
    (n : Nat) :
    Path (fun x p => (cost xs x p).power (n+1)) allowed refs initial retained fresh label mid final ↔
      Path (cost xs) allowed refs initial retained fresh label mid final := by
  constructor
  · rintro ⟨ha, hm, hf⟩
    exact ⟨ha, (min_power_iff _ _ _ _).mp hm, (min_power_iff _ _ _ _).mp hf⟩
  · rintro ⟨ha, hm, hf⟩
    exact ⟨ha, (min_power_iff _ _ _ _).mpr hm, (min_power_iff _ _ _ _).mpr hf⟩


private theorem swap_inside (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

theorem mass_rescale (xs : List X) (p : X → Nat) (c : Nat) :
    sumMass xs (fun i => c * p i) = c * sumMass xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change c * p x + sumMass xs (fun i => c * p i) = c * (p x + sumMass xs p)
    rw [ih, Nat.mul_add]

theorem product_rescale (xs : List X) (q p : X → Nat) (c : Nat) :
    weightProduct xs q (fun i => c * p i) = c^(sumMass xs q) * weightProduct xs q p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (c * p x) ^ q x * weightProduct xs q (fun i => c * p i) =
      c ^ (q x + sumMass xs q) * (p x ^ q x * weightProduct xs q p)
    rw [product_power, ih, power_add, shuffle]

theorem reference_rescale_coordinates (xs : List X) (q p : X → Nat) (c : Nat) :
    (cost xs q (fun i => c * p i)).numerator =
      c^(sumMass xs q) * (cost xs q p).numerator ∧
    (cost xs q (fun i => c * p i)).denominator =
      c^(sumMass xs q) * (cost xs q p).denominator := by
  dsimp only [cost]
  rw [mass_rescale, product_power, product_rescale, swap_inside (weightProduct xs q q), mul_assoc]
  exact ⟨rfl, rfl⟩

private theorem cancel_order (x y a b : Ratio) (k l : Nat) (hk : 0 < k) (hl : 0 < l)
    (xn : x.numerator = k*a.numerator) (xd : x.denominator = k*a.denominator)
    (yn : y.numerator = l*b.numerator) (yd : y.denominator = l*b.denominator) :
    x.below y ↔ a.below b := by
  unfold Ratio.below
  rw [xn, xd, yn, yd, shuffle, shuffle l, Nat.mul_comm l k]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.mul_pos hk hl), Nat.mul_le_mul_left _⟩

theorem reference_rescale_opt (xs : List X) (p : X → Nat) (c : Nat) (hc : 0 < c)
    (C : (X → Nat) → Prop) (q : X → Nat) :
    FiniteOpt xs (fun i => c*p i) C q ↔ FiniteOpt xs p C q := by
  have fin (x : X → Nat) : (cost xs x (fun i => c*p i)).finite ↔ (cost xs x p).finite := by
    unfold Ratio.finite
    rw [(reference_rescale_coordinates xs x p c).2]
    constructor
    · intro h
      cases he : (cost xs x p).denominator with
      | zero => rw [he, Nat.mul_zero] at h; exact False.elim (Nat.lt_irrefl _ h)
      | succ n => exact Nat.zero_lt_succ n
    · exact Nat.mul_pos (Nat.pow_pos hc)
  have ord (x y : X → Nat) :=
    cancel_order _ _ _ _ _ _ (Nat.pow_pos hc) (Nat.pow_pos hc)
      (reference_rescale_coordinates xs x p c).1 (reference_rescale_coordinates xs x p c).2
      (reference_rescale_coordinates xs y p c).1 (reference_rescale_coordinates xs y p c).2
  constructor
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, (fin q).mp hf, fun r hr h => (ord q r).mp (ho r hr ((fin r).mpr h))⟩
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, (fin q).mpr hf, fun r hr h => (ord q r).mpr (ho r hr ((fin r).mp h))⟩

def Ratio.times (x y : Ratio) : Ratio := ⟨x.numerator*y.numerator, x.denominator*y.denominator⟩
def Ratio.equalValue (x y : Ratio) : Prop := x.numerator*y.denominator = y.numerator*x.denominator

/-- Change of prior, including the normalization totals of both references.
For finite scores this is exp(N (D(q||new) - D(q||old))). -/
def referenceFactor (xs : List X) (q old new : X → Nat) : Ratio :=
  let n := sumMass xs q
  ⟨(sumMass xs new)^n * weightProduct xs q old,
   (sumMass xs old)^n * weightProduct xs q new⟩

private theorem permute_factors (a b c d e f : Nat) :
    (a*b)*((c*d)*(e*f)) = ((a*e)*(b*c))*(f*d) := by
  repeat rw [mul_assoc]
  rw [swap_inside d e f, swap_inside c e (d*f), swap_inside b e (c*(d*f)), Nat.mul_comm d f]

/-- A finite reference change really changes the score by the computed
factor. Positivity of each denominator is proved from both support checks. -/
theorem change_reference (xs : List X) (q old new : X → Nat)
    (hn : 0 < sumMass xs q) (ho : 0 < sumMass xs old)
    (hold : Supported xs q old) (hnew : Supported xs q new) :
    (cost xs q old).finite ∧ (cost xs q new).finite ∧ (referenceFactor xs q old new).finite ∧
    (cost xs q new).equalValue ((cost xs q old).times (referenceFactor xs q old new)) :=
  ⟨(cost_finite_iff xs q old hn).mpr hold, (cost_finite_iff xs q new hn).mpr hnew,
    Nat.mul_pos (Nat.pow_pos ho) ((product_positive_iff xs q new).mpr hnew),
    permute_factors _ _ _ _ _ _⟩


private theorem right_swap (a b c : Nat) : (a*b)*c = (a*c)*b := by
  rw [mul_assoc, Nat.mul_comm b c, ← mul_assoc]

theorem below_trans (x y z : Ratio) (hy : y.finite) (hxy : x.below y) (hyz : y.below z) :
    x.below z := by
  have h₁ := Nat.mul_le_mul_right z.denominator hxy
  have h₂ := Nat.mul_le_mul_right x.denominator hyz
  rw [right_swap x.numerator, right_swap y.numerator] at h₁
  rw [right_swap z.numerator] at h₂
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h₁ h₂) hy

/-- One certificate on a finite supplied candidate enumeration. The full
answer remains the predicate minAt, and preserves every equal-cost case. -/
def best {A : Type u} (f : A → Ratio) : List A → Option A
  | [] => none
  | x :: xs =>
    if (f x).denominator = 0 then best f xs
    else match best f xs with
      | none => some x
      | some y =>
        if (f x).numerator*(f y).denominator ≤ (f y).numerator*(f x).denominator then some x
        else some y

def BestSpec {A : Type u} (f : A → Ratio) (xs : List A) : Option A → Prop
  | none => ∀ q, q ∈ xs → ¬(f q).finite
  | some w => minAt f (fun q => q ∈ xs) w

theorem best_spec {A : Type u} (f : A → Ratio) (xs : List A) : BestSpec f xs (best f xs) := by
  induction xs with
  | nil => intro _ h; exact nomatch h
  | cons x xs ih =>
    by_cases hx : (f x).denominator = 0
    · have bad : ¬(f x).finite := by
        intro h; change 0 < (f x).denominator at h
        rw [hx] at h; exact Nat.lt_irrefl _ h
      rw [best, ite_eq_left hx]
      cases h : best f xs with
      | none =>
        rw [h] at ih
        intro q hq
        cases hq with
        | head => exact bad
        | tail _ hq => exact ih q hq
      | some w =>
        rw [h] at ih
        refine ⟨.tail _ ih.1, ih.2.1, ?_⟩
        intro r hr hf
        cases hr with
        | head => exact False.elim (bad hf)
        | tail _ hr => exact ih.2.2 r hr hf
    · have good : (f x).finite := Nat.pos_of_ne_zero hx
      rw [best, ite_eq_right hx]
      cases h : best f xs with
      | none =>
        rw [h] at ih
        refine ⟨.head _, good, ?_⟩
        intro r hr hf
        cases hr with
        | head => exact Nat.le_refl _
        | tail _ hr => exact False.elim (ih r hr hf)
      | some w =>
        rw [h] at ih
        dsimp only
        by_cases wins : (f x).numerator*(f w).denominator ≤ (f w).numerator*(f x).denominator
        · rw [ite_eq_left wins]
          refine ⟨.head _, good, ?_⟩
          intro r hr hf
          cases hr with
          | head => exact Nat.le_refl _
          | tail _ hr => exact below_trans _ _ _ ih.2.1 wins (ih.2.2 r hr hf)
        · rw [ite_eq_right wins]
          refine ⟨.tail _ ih.1, ih.2.1, ?_⟩
          intro r hr hf
          cases hr with
          | head => exact Nat.le_of_not_le wins
          | tail _ hr => exact ih.2.2 r hr hf

/-- The executable certificate recovers every tie by exact cross-products.
No linear order on candidates and no selection over arbitrary sets is used. -/
theorem all_ties {A : Type u} (f : A → Ratio) (xs : List A) (w q : A)
    (hw : best f xs = some w) :
    minAt f (fun r => r ∈ xs) q ↔ q ∈ xs ∧ (f q).finite ∧ (f q).equalValue (f w) := by
  have hs := best_spec f xs
  rw [hw] at hs
  constructor
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, hf, Nat.le_antisymm (ho w hs.1 hs.2.1) (hs.2.2 q hq hf)⟩
  · rintro ⟨hq, hf, he⟩
    exact ⟨hq, hf, fun r hr fr => below_trans _ _ _ hs.2.1 (Nat.le_of_eq he) (hs.2.2 r hr fr)⟩


/-- Compare logarithmic quantities with different empirical denominators.
Raising the first code to the second total and conversely compares
log(code(q))/Nq with log(code(r))/Nr without constructing a root. -/
def perMassBelow (xs : List X) (q r : X → Nat) (a b : Ratio) : Prop :=
  (a.power (sumMass xs r)).below (b.power (sumMass xs q))

def normalizedMinAt (xs : List X) (f : (X → Nat) → Ratio) (C : (X → Nat) → Prop)
    (q : X → Nat) : Prop :=
  C q ∧ (f q).finite ∧ ∀ r, C r → (f r).finite → perMassBelow xs q r (f q) (f r)

def NormalizedOpt (xs : List X) (p : X → Nat) (C : (X → Nat) → Prop) (q : X → Nat) : Prop :=
  normalizedMinAt xs (fun x => cost xs x p) C q

def NormalizedMax (xs : List X) (C : (X → Nat) → Prop) (q : X → Nat) : Prop :=
  C q ∧ ∀ r, C r → perMassBelow xs r q (shannon xs r) (shannon xs q)

private theorem cross_counting (a b k d e : Nat) (hk : 0 < k) :
    (a*k)*e ≤ (b*k)*d ↔ e*a ≤ d*b := by
  rw [right_swap a, right_swap b, Nat.mul_comm a e, Nat.mul_comm b d]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hk, Nat.mul_le_mul_right _⟩

theorem normalized_counting_order (xs : List X) (q r : X → Nat) (atoms : 0 < xs.length) :
    perMassBelow xs q r (cost xs q (fun _ => 1)) (cost xs r (fun _ => 1)) ↔
    perMassBelow xs r q (shannon xs r) (shannon xs q) := by
  rw [counting_coordinates, counting_coordinates]
  dsimp only [perMassBelow, Ratio.power, Ratio.below, shannon]
  rw [product_power, product_power, power_mul xs.length, power_mul xs.length,
    Nat.mul_comm (sumMass xs r) (sumMass xs q)]
  exact cross_counting _ _ _ _ _ (Nat.pow_pos atoms)

/-- All rational counting-prior comparisons on the named atom enumeration,
even when feasible histograms have different positive totals. -/
theorem normalized_counting_opt_iff (xs : List X) (C : (X → Nat) → Prop) (q : X → Nat)
    (laws : ∀ x, C x → 0 < sumMass xs x) (atoms : 0 < xs.length) :
    NormalizedOpt xs (fun _ => 1) C q ↔ NormalizedMax xs C q := by
  have fin (x : X → Nat) (hx : C x) : (cost xs x (fun _ => 1)).finite :=
    (cost_finite_iff xs x _ (laws x hx)).mpr (fun _ _ _ => Nat.zero_lt_one)
  constructor
  · rintro ⟨hq, _, ho⟩
    exact ⟨hq, fun r hr => (normalized_counting_order xs q r atoms).mp (ho r hr (fin r hr))⟩
  · rintro ⟨hq, ho⟩
    exact ⟨hq, fin q hq, fun r hr _ => (normalized_counting_order xs q r atoms).mpr (ho r hr)⟩

theorem fixed_grid_normalized_iff (xs : List X) (p : X → Nat) (C : (X → Nat) → Prop)
    (n : Nat) (law : ∀ x, C x → sumMass xs x = n+1) (q : X → Nat) :
    NormalizedOpt xs p C q ↔ FiniteOpt xs p C q := by
  have ord (x y : X → Nat) (hx : C x) (hy : C y) :
      perMassBelow xs x y (cost xs x p) (cost xs y p) ↔ (cost xs x p).below (cost xs y p) := by
    unfold perMassBelow
    rw [law x hx, law y hy]
    exact powered_below_iff _ _ _
  constructor
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, hf, fun r hr h => (ord q r hq hr).mp (ho r hr h)⟩
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, hf, fun r hr h => (ord q r hq hr).mpr (ho r hr h)⟩


private theorem congrTwo (op : Nat → Nat → Nat) {a b c d : Nat}
    (h : a = b) (k : c = d) : op a c = op b d := by cases h; cases k; rfl

private theorem list_mass_congr (xs : List X) (p r : X → Nat) (h : ∀ i, i ∈ xs → p i = r i) :
    sumMass xs p = sumMass xs r := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    exact congrTwo Nat.add (h i (.head _)) (ih (fun j hj => h j (.tail _ hj)))

theorem list_product_congr (xs : List X) (q p r : X → Nat)
    (h : ∀ i, i ∈ xs → p i = r i) : weightProduct xs q p = weightProduct xs q r := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    exact congrTwo Nat.mul (congrArg (fun a => a^(q i)) (h i (.head _)))
      (ih (fun j hj => h j (.tail _ hj)))

def swapLabels [DecidableEq X] (a b i : X) : X := if i = a then b else if i = b then a else i

/-- Transposition invariance forces all listed reference entries to equal
the one at a supplied listed atom. Their total is cardinality times weight. -/
theorem symmetric_counting [DecidableEq X] (xs : List X) (p : X → Nat) (a : X)
    (ha : a ∈ xs) (symm : ∀ i, i ∈ xs → ∀ j, j ∈ xs → ∀ z, z ∈ xs → p (swapLabels i j z) = p z) :
    (∀ i, i ∈ xs → p i = p a) ∧ sumMass xs p = p a * xs.length := by
  have one (i : X) (hi : i ∈ xs) : p i = p a := by
    have h := symm a ha i hi a ha
    unfold swapLabels at h
    rw [ite_eq_left (Eq.refl a)] at h
    exact h
  refine ⟨one, ?_⟩
  calc sumMass xs p = sumMass xs (fun _ => p a * 1) :=
          list_mass_congr _ _ _ (fun i hi => (one i hi).trans (Nat.mul_one _).symm)
       _ = p a * sumMass xs (fun _ => 1) := mass_rescale xs (fun _ => 1) (p a)
       _ = p a * xs.length := congrArg (fun n => p a*n) (counting_reference_total xs)

theorem cost_reference_congr (xs : List X) (q p r : X → Nat)
    (h : ∀ i, i ∈ xs → p i = r i) : cost xs q p = cost xs q r := by
  dsimp only [cost]
  rw [list_mass_congr xs p r h, list_product_congr xs q p r h]

/-- Read one table in blocks of digits of a new logarithm base b^k. The
identity concerns a named base conversion, including zero-mass cells. -/
theorem rebase_powers (xs : List X) (q p levels : X → Nat) (radix block : Nat)
    (cells : ∀ i, i ∈ xs → 0 < q i → p i = (radix^(block+1))^(levels i)) :
    weightProduct xs q p = radix ^ ((block+1) * weightedSum xs q levels) :=
  (weighted_power_network xs q p levels (radix^(block+1)) cells).trans (power_mul _ _ _)

def twoCounts (a b : Nat) : Bool → Nat
  | false => a
  | true => b

/-- Four actual scores exhibit reversal when the prior changes on the
same two atoms. The two concentrated final laws each have denominator 2. -/
theorem binary_prior_reversal :
    cost [false,true] (twoCounts 2 0) (twoCounts 3 1) = ⟨64,36⟩ ∧
    cost [false,true] (twoCounts 0 2) (twoCounts 3 1) = ⟨64,4⟩ ∧
    cost [false,true] (twoCounts 2 0) (twoCounts 1 3) = ⟨64,4⟩ ∧
    cost [false,true] (twoCounts 0 2) (twoCounts 1 3) = ⟨64,36⟩ ∧
    (cost [false,true] (twoCounts 0 2) (twoCounts 2 0)).denominator = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


private theorem powers_swap (a : Ratio) (n k : Nat) : (a.power n).power k = (a.power k).power n := by
  dsimp only [Ratio.power]
  rw [power_mul, power_mul, power_mul, power_mul, Nat.mul_comm n k]

theorem normalized_min_power_iff (xs : List X) (f : (X → Nat) → Ratio)
    (C : (X → Nat) → Prop) (q : X → Nat) (k : Nat) :
    normalizedMinAt xs (fun x => (f x).power (k+1)) C q ↔ normalizedMinAt xs f C q := by
  have ord (x y : X → Nat) : perMassBelow xs x y ((f x).power (k+1)) ((f y).power (k+1)) ↔
      perMassBelow xs x y (f x) (f y) := by
    unfold perMassBelow
    rw [powers_swap (f x), powers_swap (f y)]
    exact powered_below_iff _ _ _
  constructor
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, (powered_finite_iff _ _).mp hf, fun r hr h =>
      (ord q r).mp (ho r hr ((powered_finite_iff _ _).mpr h))⟩
  · rintro ⟨hq, hf, ho⟩
    exact ⟨hq, (powered_finite_iff _ _).mpr hf, fun r hr h =>
      (ord q r).mpr (ho r hr ((powered_finite_iff _ _).mp h))⟩

def NormalizedPath (xs : List X) (f : (X → Nat) → (X → Nat) → Ratio)
    (allowed : R → Prop) (refs : R → X → Nat)
    (initial retained fresh : (X → Nat) → Prop) (label : R) (mid final : X → Nat) : Prop :=
  allowed label ∧ normalizedMinAt xs (fun x => f x (refs label)) initial mid ∧
    normalizedMinAt xs (fun x => f x mid) (fun x => retained x ∧ fresh x) final

/-- Change of positive integer log-score unit on both links, including
arbitrary positive and differing totals on the rational feasible sets. -/
theorem normalized_paths_power_iff (xs : List X) (allowed : R → Prop) (refs : R → X → Nat)
    (initial retained fresh : (X → Nat) → Prop) (label : R) (mid final : X → Nat)
    (k : Nat) :
    NormalizedPath xs (fun x p => (cost xs x p).power (k+1))
      allowed refs initial retained fresh label mid final ↔
    NormalizedPath xs (cost xs) allowed refs initial retained fresh label mid final := by
  constructor
  · rintro ⟨ha, hm, hf⟩
    exact ⟨ha, (normalized_min_power_iff xs _ _ _ _).mp hm,
      (normalized_min_power_iff xs _ _ _ _).mp hf⟩
  · rintro ⟨ha, hm, hf⟩
    exact ⟨ha, (normalized_min_power_iff xs _ _ _ _).mpr hm,
      (normalized_min_power_iff xs _ _ _ _).mpr hf⟩


/-- An empty enumeration and a nonempty entirely unsupported enumeration
both have no certificate. The enumeration remains part of the answer. -/
theorem best_none_iff {A : Type u} (f : A → Ratio) (xs : List A) :
    best f xs = none ↔ ∀ q, q ∈ xs → ¬ (f q).finite := by
  have hs := best_spec f xs
  constructor
  · intro h
    rw [h] at hs
    exact hs
  · intro h
    cases hw : best f xs with
    | none => rfl
    | some w =>
      rw [hw] at hs
      exact False.elim (h w hs.1 hs.2.1)


def Ratio.inflate (a : Ratio) (k : Nat) : Ratio := ⟨k*a.numerator, k*a.denominator⟩

private theorem power_inflate (a : Ratio) (k n : Nat) :
    (a.inflate k).power n = (a.power n).inflate (k^n) := by
  dsimp only [Ratio.inflate, Ratio.power]
  rw [product_power, product_power]

private theorem power_pair (a : Ratio) (j k : Nat) :
    (a.power j).power k = a.power (j*k) := by
  dsimp only [Ratio.power]
  rw [power_mul, power_mul]

private theorem positive_power_order (a b : Ratio) (k : Nat) (hk : 0 < k) :
    (a.power k).below (b.power k) ↔ a.below b := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k => exact powered_below_iff _ _ _

private theorem positive_inflate_finite (a : Ratio) (k : Nat) (hk : 0 < k) :
    (a.inflate k).finite ↔ a.finite := by
  change 0 < k * a.denominator ↔ 0 < a.denominator
  constructor
  · intro h
    cases hd : a.denominator with
    | zero => rw [hd, Nat.mul_zero] at h; exact False.elim (Nat.lt_irrefl _ h)
    | succ n => exact Nat.zero_lt_succ n
  · exact Nat.mul_pos hk

private theorem positive_power_finite (a : Ratio) (k : Nat) (hk : 0 < k) :
    (a.power k).finite ↔ a.finite := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k => exact powered_finite_iff _ _

theorem weight_rescale (xs : List X) (q p : X → Nat) (c : Nat) :
    weightProduct xs (fun i => c*q i) p = (weightProduct xs q p)^c := by
  induction xs with
  | nil => exact (Nat.one_pow _).symm
  | cons x xs ih =>
    change p x ^ (c*q x) * weightProduct xs (fun i => c*q i) p =
      (p x ^ q x * weightProduct xs q p)^c
    rw [product_power, power_mul, Nat.mul_comm c (q x), ih]

/-- Repeating every observation c times represents the same normalized
candidate. Its raw likelihood code gains both a power and a common factor. -/
theorem candidate_rescale_coordinates (xs : List X) (q p : X → Nat) (c : Nat) :
    cost xs (fun i => c*q i) p = ((cost xs q p).power c).inflate ((c^(sumMass xs q))^c) := by
  dsimp only [cost, Ratio.power, Ratio.inflate]
  rw [mass_rescale, weight_rescale, weight_rescale, product_rescale,
    Nat.mul_comm c (sumMass xs q)]
  rw [← power_mul (sumMass xs p), ← power_mul (sumMass xs q * c), Nat.mul_comm (sumMass xs q) c]
  rw [product_power, product_power c (sumMass xs q), product_power, product_power, product_power]
  congr 1
  · exact mul_assoc _ _ _
  · exact (swap_inside _ _ _).trans (Eq.refl _)

theorem normalized_candidate_order (xs : List X) (q r p : X → Nat) (c : Nat) (hc : 0 < c) :
    perMassBelow xs (fun i => c*q i) r (cost xs (fun i => c*q i) p) (cost xs r p) ↔
    perMassBelow xs q r (cost xs q p) (cost xs r p) := by
  unfold perMassBelow
  rw [candidate_rescale_coordinates, mass_rescale, power_inflate,
    powers_swap (cost xs q p) c (sumMass xs r), Nat.mul_comm c (sumMass xs q),
    ← power_pair (cost xs r p)]
  exact (cancel_order _ _ _ _ _ 1 (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos hc))) Nat.zero_lt_one
    rfl rfl (Nat.one_mul _).symm (Nat.one_mul _).symm).trans
    (positive_power_order _ _ c hc)

/-- Membership predicates may mention the representation. Their agreement
on the two named representatives is the precise condition on constraints. -/
theorem normalized_opt_candidate_rescale (xs : List X) (q p : X → Nat) (c : Nat) (hc : 0 < c)
    (C : (X → Nat) → Prop) (compatible : C (fun i => c*q i) ↔ C q) :
    NormalizedOpt xs p C (fun i => c*q i) ↔ NormalizedOpt xs p C q := by
  have fin : (cost xs (fun i => c*q i) p).finite ↔ (cost xs q p).finite := by
    rw [candidate_rescale_coordinates]
    exact (positive_inflate_finite _ _ (Nat.pow_pos (Nat.pow_pos hc))).trans
      (positive_power_finite _ _ hc)
  constructor
  · rintro ⟨hq, hf, hmin⟩
    exact ⟨compatible.mp hq, fin.mp hf, fun r hr h =>
      (normalized_candidate_order xs q r p c hc).mp (hmin r hr h)⟩
  · rintro ⟨hq, hf, hmin⟩
    exact ⟨compatible.mpr hq, fin.mpr hf, fun r hr h =>
      (normalized_candidate_order xs q r p c hc).mpr (hmin r hr h)⟩


private theorem exponent_congr (xs : List X) (a b p : X → Nat)
    (h : ∀ i, i ∈ xs → a i = b i) : weightProduct xs a p = weightProduct xs b p := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    exact congrTwo Nat.mul (congrArg (fun k => (p i)^k) (h i (.head _)))
      (ih (fun j hj => h j (.tail _ hj)))

private theorem candidate_congr (xs : List X) (a b p : X → Nat)
    (h : ∀ i, i ∈ xs → a i = b i) : cost xs a p = cost xs b p := by
  dsimp only [cost]
  rw [exponent_congr xs a b a h, list_product_congr xs b a b h,
    exponent_congr xs a b p h, list_mass_congr xs a b h]

private theorem candidate_finite_rescale (xs : List X) (q p : X → Nat) (c : Nat) (hc : 0 < c) :
    (cost xs (fun i => c*q i) p).finite ↔ (cost xs q p).finite := by
  rw [candidate_rescale_coordinates]
  exact (positive_inflate_finite _ _ (Nat.pow_pos (Nat.pow_pos hc))).trans
    (positive_power_finite _ _ hc)

/-- Two arbitrary count tables represent the same rational law when their
normalized atom coordinates agree by cross multiplication on the enumeration. -/
def sameLaw (xs : List X) (q r : X → Nat) : Prop :=
  0 < sumMass xs q ∧ 0 < sumMass xs r ∧
    ∀ i, i ∈ xs → sumMass xs r * q i = sumMass xs q * r i

theorem normalized_opt_same_law (xs : List X) (p q s : X → Nat) (C : (X → Nat) → Prop)
    (same : sameLaw xs q s) (compatible : C q ↔ C s) :
    NormalizedOpt xs p C q ↔ NormalizedOpt xs p C s := by
  obtain ⟨hq, hs, he⟩ := same
  let a := fun i => sumMass xs s * q i
  let b := fun i => sumMass xs q * s i
  have hab := candidate_congr xs a b p he
  have tot := list_mass_congr xs a b he
  have middleFinite : (cost xs a p).finite ↔ (cost xs b p).finite := by rw [hab]
  have fin := ((candidate_finite_rescale xs q p _ hs).symm.trans middleFinite).trans
    (candidate_finite_rescale xs s p _ hq)
  have ord (r : X → Nat) : perMassBelow xs q r (cost xs q p) (cost xs r p) ↔
      perMassBelow xs s r (cost xs s p) (cost xs r p) := by
    have mid : perMassBelow xs a r (cost xs a p) (cost xs r p) ↔
        perMassBelow xs b r (cost xs b p) (cost xs r p) := by
      unfold perMassBelow; rw [hab, tot]
    exact ((normalized_candidate_order xs q r p _ hs).symm.trans mid).trans
      (normalized_candidate_order xs s r p _ hq)
  constructor
  · rintro ⟨hh, hf, hmin⟩
    exact ⟨compatible.mp hh, fin.mp hf, fun r hr f => (ord r).mp (hmin r hr f)⟩
  · rintro ⟨hh, hf, hmin⟩
    exact ⟨compatible.mpr hh, fin.mpr hf, fun r hr f => (ord r).mpr (hmin r hr f)⟩

private theorem congrTwoRatio {a b : Ratio} (h : a.numerator = b.numerator)
    (k : a.denominator = b.denominator) : a = b := by
  cases a; cases b; cases h; cases k; rfl

theorem normalized_opt_reference_rescale (xs : List X) (p : X → Nat) (c : Nat) (hc : 0 < c)
    (C : (X → Nat) → Prop) (q : X → Nat) :
    NormalizedOpt xs (fun i => c*p i) C q ↔ NormalizedOpt xs p C q := by
  have coords (x : X → Nat) :
      cost xs x (fun i => c*p i) = (cost xs x p).inflate (c^(sumMass xs x)) := by
    obtain ⟨h,g⟩ := reference_rescale_coordinates xs x p c
    exact congrTwoRatio h g
  have fin (x : X → Nat) : (cost xs x (fun i => c*p i)).finite ↔ (cost xs x p).finite := by
    rw [coords]; exact positive_inflate_finite _ _ (Nat.pow_pos hc)
  have ord (x y : X → Nat) : perMassBelow xs x y (cost xs x (fun i => c*p i))
      (cost xs y (fun i => c*p i)) ↔ perMassBelow xs x y (cost xs x p) (cost xs y p) := by
    unfold perMassBelow
    rw [coords, coords, power_inflate, power_inflate]
    exact cancel_order _ _ _ _ _ _ (Nat.pow_pos (Nat.pow_pos hc)) (Nat.pow_pos (Nat.pow_pos hc))
      rfl rfl rfl rfl
  constructor
  · rintro ⟨hh, hf, ho⟩
    exact ⟨hh, (fin q).mp hf, fun r hr h => (ord q r).mp (ho r hr ((fin r).mpr h))⟩
  · rintro ⟨hh, hf, ho⟩
    exact ⟨hh, (fin q).mpr hf, fun r hr h => (ord q r).mpr (ho r hr ((fin r).mp h))⟩


theorem normalized_opt_same_reference (xs : List X) (p s q : X → Nat)
    (C : (X → Nat) → Prop) (same : sameLaw xs p s) :
    NormalizedOpt xs p C q ↔ NormalizedOpt xs s C q := by
  obtain ⟨hp, hs, he⟩ := same
  let a := fun i => sumMass xs s * p i
  let b := fun i => sumMass xs p * s i
  have eqcost (x : X → Nat) := cost_reference_congr xs x a b he
  have mid : NormalizedOpt xs a C q ↔ NormalizedOpt xs b C q := by
    dsimp only [NormalizedOpt, normalizedMinAt]
    constructor
    · rintro ⟨hh, hf, ho⟩
      refine ⟨hh, eqcost q ▸ hf, ?_⟩
      intro r hr h
      rw [← eqcost q, ← eqcost r]
      exact ho r hr ((eqcost r).symm ▸ h)
    · rintro ⟨hh, hf, ho⟩
      refine ⟨hh, (eqcost q).symm ▸ hf, ?_⟩
      intro r hr h
      rw [eqcost q, eqcost r]
      exact ho r hr (eqcost r ▸ h)
  exact ((normalized_opt_reference_rescale xs p _ hs C q).symm.trans mid).trans
    (normalized_opt_reference_rescale xs s _ hp C q)

/-- Re-encoding the intermediate law preserves its entire two-stage role,
both as a candidate at the first link and a prior at the second link. -/
theorem normalized_path_same_mid (xs : List X) (allowed : R → Prop) (refs : R → X → Nat)
    (initial retained fresh : (X → Nat) → Prop) (label : R) (a b final : X → Nat)
    (same : sameLaw xs a b) (gates : initial a ↔ initial b) :
    NormalizedPath xs (cost xs) allowed refs initial retained fresh label a final ↔
      NormalizedPath xs (cost xs) allowed refs initial retained fresh label b final := by
  have first := normalized_opt_same_law xs (refs label) a b initial same gates
  have second := normalized_opt_same_reference xs a b final (fun x => retained x ∧ fresh x) same
  exact ⟨fun ⟨hr, h₁, h₂⟩ => ⟨hr, first.mp h₁, second.mp h₂⟩,
    fun ⟨hr, h₁, h₂⟩ => ⟨hr, first.mpr h₁, second.mpr h₂⟩⟩

end Edition.Optimization

#print axioms Edition.Optimization.shuffle
#print axioms Edition.Optimization.power_add
#print axioms Edition.Optimization.product_power
#print axioms Edition.Optimization.sumMass
#print axioms Edition.Optimization.weightProduct
#print axioms Edition.Optimization.weightedSum
#print axioms Edition.Optimization.Supported
#print axioms Edition.Optimization.product_positive_iff
#print axioms Edition.Optimization.weighted_power_network
#print axioms Edition.Optimization.Ratio
#print axioms Edition.Optimization.Ratio.below
#print axioms Edition.Optimization.Ratio.finite
#print axioms Edition.Optimization.Ratio.power
#print axioms Edition.Optimization.cost
#print axioms Edition.Optimization.shannon
#print axioms Edition.Optimization.cost_finite_iff
#print axioms Edition.Optimization.powered_below_iff
#print axioms Edition.Optimization.powered_finite_iff
#print axioms Edition.Optimization.minAt
#print axioms Edition.Optimization.FiniteOpt
#print axioms Edition.Optimization.CountingMax
#print axioms Edition.Optimization.min_power_iff
#print axioms Edition.Optimization.counting_reference_total
#print axioms Edition.Optimization.counting_coordinates
#print axioms Edition.Optimization.counting_order
#print axioms Edition.Optimization.counting_opt_iff
#print axioms Edition.Optimization.finite_opt_on_face
#print axioms Edition.Optimization.Path
#print axioms Edition.Optimization.paths_power_iff
#print axioms Edition.Optimization.mass_rescale
#print axioms Edition.Optimization.product_rescale
#print axioms Edition.Optimization.reference_rescale_coordinates
#print axioms Edition.Optimization.reference_rescale_opt
#print axioms Edition.Optimization.Ratio.times
#print axioms Edition.Optimization.Ratio.equalValue
#print axioms Edition.Optimization.referenceFactor
#print axioms Edition.Optimization.change_reference
#print axioms Edition.Optimization.below_trans
#print axioms Edition.Optimization.best
#print axioms Edition.Optimization.BestSpec
#print axioms Edition.Optimization.best_spec
#print axioms Edition.Optimization.all_ties
#print axioms Edition.Optimization.perMassBelow
#print axioms Edition.Optimization.normalizedMinAt
#print axioms Edition.Optimization.NormalizedOpt
#print axioms Edition.Optimization.NormalizedMax
#print axioms Edition.Optimization.normalized_counting_order
#print axioms Edition.Optimization.normalized_counting_opt_iff
#print axioms Edition.Optimization.fixed_grid_normalized_iff
#print axioms Edition.Optimization.list_product_congr
#print axioms Edition.Optimization.swapLabels
#print axioms Edition.Optimization.symmetric_counting
#print axioms Edition.Optimization.cost_reference_congr
#print axioms Edition.Optimization.rebase_powers
#print axioms Edition.Optimization.twoCounts
#print axioms Edition.Optimization.binary_prior_reversal
#print axioms Edition.Optimization.normalized_min_power_iff
#print axioms Edition.Optimization.NormalizedPath
#print axioms Edition.Optimization.normalized_paths_power_iff
#print axioms Edition.Optimization.best_none_iff
#print axioms Edition.Optimization.Ratio.inflate
#print axioms Edition.Optimization.weight_rescale
#print axioms Edition.Optimization.candidate_rescale_coordinates
#print axioms Edition.Optimization.normalized_candidate_order
#print axioms Edition.Optimization.normalized_opt_candidate_rescale
#print axioms Edition.Optimization.sameLaw
#print axioms Edition.Optimization.normalized_opt_same_law
#print axioms Edition.Optimization.normalized_opt_reference_rescale
#print axioms Edition.Optimization.normalized_opt_same_reference
#print axioms Edition.Optimization.normalized_path_same_mid
