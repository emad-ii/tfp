import Edition.RationalKL

namespace Edition.LogOrder
open Edition.PointScore Edition.LogBracket Edition.Optimization
open Edition.Arithmetic (mul_assoc)

/-- On reciprocal mass x = D/N, this is the strict lower cut m/n < log₂(N/D)
for positive n. The formula at n=0 is always false. -/
def cut (x : Mass) (m n : Nat) : Prop := x.num^n * 2^m < x.den^n

private theorem rotate (a b c : Nat) : (a*b)*c = (c*b)*a :=
  (Nat.mul_comm (a*b) c).trans ((congrArg (c*·) (Nat.mul_comm a b)).trans (mul_assoc _ _ _).symm)

private theorem switchLast (a b c : Nat) : (a*b)*c = (a*c)*b :=
  (mul_assoc _ _ _).trans ((congrArg (a*·) (Nat.mul_comm b c)).trans (mul_assoc _ _ _).symm)

theorem cut_mono (x y : Mass) (h : x.den*y.num ≤ y.den*x.num) (m n : Nat) :
    cut x m n → cut y m n := by
  intro hit
  have order := Nat.pow_le_pow_left h n
  rw [product_power, product_power] at order
  have step := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hit (Nat.pow_pos y.positive)) order
  exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_right (x.num^n) bad)
    ((rotate (x.num^n) (2^m) (y.num^n)) ▸ step)

private theorem upper_factor (y : Mass) (n : Nat) :
    y.num^n * 2^(upper y n) ≤ y.den^n * 2 := by
  cases h : upper y n with
  | zero =>
    change y.num^n * 1 ≤ _
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.pow_le_pow_left y.bounded n)
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
  | succ j =>
    have lo := (upper_spec y n).2 j h
    exact (mul_assoc (y.num^n) (2^j) 2) ▸ Nat.mul_le_mul_right 2 (Nat.le_of_lt lo)

/-- A dyadic denominator suffices to distinguish any strictly ordered ratios. -/
theorem separating_cut (x y : Mass) (h : y.den*x.num < x.den*y.num) :
    let k := y.den*x.num
    let m := upper y (2^k)
    cut x m (2^k) ∧ ¬ cut y m (2^k) := by
  let k := y.den*x.num
  let n := 2^k
  let m := upper y n
  have pos := Nat.mul_pos (Nat.lt_of_lt_of_le y.positive y.bounded) x.positive
  have gap : (y.den*x.num)^n * 2 < (x.den*y.num)^n :=
    LogSeparation.strict_power_gap pos h
  rw [product_power, product_power] at gap
  have bound := Nat.mul_le_mul_right (x.num^n) (upper_factor y n)
  rw [switchLast (y.den^n) 2 (x.num^n)] at bound
  have sep := Nat.lt_of_le_of_lt bound gap
  rw [rotate (y.num^n) (2^(upper y n)) (x.num^n)] at sep
  exact ⟨Nat.lt_of_not_ge (fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_right (y.num^n) bad) sep),
    Nat.not_lt_of_ge (upper_spec y n).1⟩

theorem cut_order_iff (x y : Mass) :
    (∀ m n, cut x m n → cut y m n) ↔ x.den*y.num ≤ y.den*x.num := by
  refine ⟨fun order => Nat.le_of_not_lt fun h => ?_, cut_mono x y⟩
  have s := separating_cut x y h
  exact s.2 (order _ _ s.1)

theorem cut_iff_lt_upper (x : Mass) (m n : Nat) : cut x m n ↔ m < upper x n := by
  refine ⟨LogReal.index_lt_upper _ _ _, fun lt => ?_⟩
  exact Nat.lt_of_not_ge fun hi => Nat.not_lt_of_ge (LogReal.upper_minimal x n m hi) lt

/-- The numerators are the actual digits of the previously constructed log values. -/
theorem stream_order_iff (x y : Mass) :
    (∀ k, (LogReal.minusLogTwo x).numerator k ≤ (LogReal.minusLogTwo y).numerator k) ↔
      x.den*y.num ≤ y.den*x.num := by
  constructor
  · intro order
    apply Nat.le_of_not_lt
    intro bad
    have s := separating_cut x y bad
    exact Nat.not_lt_of_ge (order _) ((cut_iff_lt_upper _ _ _).mp s.1)
  · intro h k
    apply Nat.le_of_not_lt
    intro bad
    exact Nat.not_lt_of_ge (upper_spec y (2^k)).1 (cut_mono x y h _ _
      ((cut_iff_lt_upper x _ _).mpr bad))

private theorem pow_comp (a n k : Nat) : a^(n*k) = (a^n)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, power_add, ih]
    rfl

private theorem pow_strict_iff (a b k : Nat) (hk : 0 < k) : a^k < b^k ↔ a < b := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.pow_le_pow_left bad _) h
  · intro h
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k =>
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt h) k))
        (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) h)))

private theorem rescale_cut (x : Mass) (m n k : Nat) (hk : 0 < k) :
    cut x (m*k) (n*k) ↔ cut x m n := by
  unfold cut
  rw [pow_comp x.num n k, pow_comp 2 m k, pow_comp x.den n k, ← product_power]
  exact pow_strict_iff _ _ _ hk

private theorem power_cut (x : Mass) (e m n : Nat) :
    cut (x.pow e) m n ↔ cut x m (n*e) := by
  unfold cut
  rw [(power_components x e).1, (power_components x e).2, Nat.mul_comm n e,
    pow_comp x.num e n, pow_comp x.den e n]

/-- Divide each logarithmic value by its own positive integer scale. -/
theorem scaled_cut_order_iff (x y : Mass) (f g : Nat) (hf : 0 < f) (hg : 0 < g) :
    (∀ m n, cut x (m*f) n → cut y (m*g) n) ↔
      x.den^g*y.num^f ≤ y.den^f*x.num^g := by
  have comp := cut_order_iff (x.pow g) (y.pow f)
  rw [(power_components x g).1, (power_components x g).2,
    (power_components y f).1, (power_components y f).2] at comp
  refine Iff.trans ?_ comp
  constructor
  · intro order m n hit
    have a := (rescale_cut x m (n*g) f hf).mpr ((power_cut x g m n).mp hit)
    have b := order m _ a
    rw [switchLast n g f] at b
    exact (power_cut y f m n).mpr ((rescale_cut y m (n*f) g hg).mp b)
  · intro order m n hit
    have a := (power_cut x g ((m*f)*g) n).mpr ((rescale_cut x (m*f) n g hg).mpr hit)
    have b := (power_cut y f ((m*f)*g) n).mp (order _ _ a)
    rw [switchLast m f g] at b
    exact (rescale_cut y (m*g) n f hf).mp b

private theorem gap_with_margin {a b : Nat} (hb : 0 < b) (h : b < a) (d : Nat) :
    ∃ k, b^(2^k)*2^d < a^(2^k) := by
  have gap := LogSeparation.strict_power_gap hb h
  have h₂ : 0 < 2^d := Nat.pow_pos (by decide)
  have larger := (pow_strict_iff _ _ _ h₂).mpr gap
  rw [product_power] at larger
  refine ⟨b+d, ?_⟩
  rw [power_add 2 b d, pow_comp b, pow_comp a]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.le_of_lt (Nat.lt_two_pow_self (n := d))))) larger

/-- A rational threshold lies strictly below a bracketed bit value once it is
strictly below one of the signed lower endpoints. Products avoid division.
The zero-denominator case is false. -/
def lowerCut (b : RationalKL.BitValue) (m n : Nat) : Prop :=
  ∃ k, (m*b.divisor)*2^k + n < n*b.stream.numerator k

private theorem lower_iff (x : Mass) (m n : Nat) :
    (∃ k, m*2^k + n < n*upper x (2^k)) ↔ cut x m n := by
  constructor
  · rintro ⟨k, visible⟩
    let t := 2^k
    have ht : 0 < t := Nat.pow_pos (by decide)
    have hn : 0 < n := by
      cases n with
      | zero => exact (Nat.not_lt_zero _ ((Nat.zero_mul _) ▸ visible)).elim
      | succ j => exact Nat.zero_lt_succ j
    have digit : m*t + n < n*upper x t := visible
    cases hu : upper x t with
    | zero =>
      rw [hu, Nat.mul_zero] at digit
      exact (Nat.not_lt_zero _ digit).elim
    | succ j =>
      rw [hu, Nat.mul_succ] at digit
      have threshold : m*t < j*n := (Nat.mul_comm n j) ▸ Nat.lt_of_add_lt_add_right digit
      have lo := (pow_strict_iff _ _ n hn).mpr ((upper_spec x t).2 j hu)
      rw [product_power, ← pow_comp x.num, ← pow_comp 2, ← pow_comp x.den, Nat.mul_comm t n] at lo
      apply (rescale_cut x m n t ht).mp
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by decide : 0<2) (Nat.le_of_lt threshold))) lo
  · intro hit
    obtain ⟨k, gap⟩ := gap_with_margin
      (Nat.mul_pos (Nat.pow_pos x.positive) (Nat.pow_pos (by decide : 0<2))) hit n
    let t := 2^k
    change (x.num^n*2^m)^t*2^n < (x.den^n)^t at gap
    rw [product_power, ← pow_comp x.num, ← pow_comp 2, ← pow_comp x.den,
      mul_assoc, ← power_add] at gap
    have ub := Nat.pow_le_pow_left (upper_spec x t).1 n
    rw [product_power, ← pow_comp x.den, ← pow_comp x.num, ← pow_comp 2, Nat.mul_comm t n,
      Nat.mul_comm (upper x t) n] at ub
    refine ⟨k, Nat.lt_of_not_ge fun bad => ?_⟩
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0<2) bad)) (Nat.lt_of_lt_of_le gap ub)

theorem bracket_cut_iff (x : Mass) (f : Nat) (hf : 0 < f) (m n : Nat) :
    lowerCut ⟨f,hf,LogReal.minusLogTwo x⟩ m n ↔ cut x (m*f) n :=
  lower_iff x (m*f) n

theorem bit_order_iff (x y : Mass) (f g : Nat) (hf : 0 < f) (hg : 0 < g) :
    (∀ m n, lowerCut ⟨f,hf,LogReal.minusLogTwo x⟩ m n →
      lowerCut ⟨g,hg,LogReal.minusLogTwo y⟩ m n) ↔ x.den^g*y.num^f ≤ y.den^f*x.num^g := by
  apply Iff.trans _ (scaled_cut_order_iff x y f g hf hg)
  exact ⟨fun h m n a => (bracket_cut_iff y g hg m n).mp (h m n ((bracket_cut_iff x f hf m n).mpr a)),
    fun h m n a => (bracket_cut_iff y g hg m n).mpr (h m n ((bracket_cut_iff x f hf m n).mp a))⟩

/-- The finite KL bit-value order agrees with the optimizer at unequal totals. -/
theorem kl_order_iff {X : Type u} (xs : List X) (q r p : X → Nat)
    (hq : 0 < sumMass xs q) (hr : 0 < sumMass xs r) (hp : 0 < sumMass xs p)
    (fq : (cost xs q p).finite) (fr : (cost xs r p).finite) :
    (∀ m n, lowerCut (RationalKL.finiteValue xs q p hq hp fq) m n →
      lowerCut (RationalKL.finiteValue xs r p hr hp fr) m n) ↔
    perMassBelow xs q r (cost xs q p) (cost xs r p) :=
  bit_order_iff (RationalKL.reciprocal xs q p hq hp fq)
    (RationalKL.reciprocal xs r p hr hp fr) _ _ hq hr

/-- On a class of positive-mass histograms, the optimizer minimizes the actual
finite KL cuts against every feasible competitor with finite cost. -/
theorem normalized_opt_iff {X : Type u} (xs : List X) (p : X → Nat)
    (hp : 0 < sumMass xs p) (C : (X → Nat) → Prop)
    (positive : ∀ r, C r → 0 < sumMass xs r) (q : X → Nat) :
    NormalizedOpt xs p C q ↔
    ∃ (hq : C q) (fq : (cost xs q p).finite),
      ∀ (r : X → Nat) (hr : C r) (fr : (cost xs r p).finite) (m n : Nat),
        lowerCut (RationalKL.finiteValue xs q p (positive q hq) hp fq) m n →
        lowerCut (RationalKL.finiteValue xs r p (positive r hr) hp fr) m n := by
  constructor
  · rintro ⟨hq, fq, minimal⟩
    exact ⟨hq, fq, fun r hr fr =>
      (kl_order_iff xs q r p (positive q hq) (positive r hr) hp fq fr).mpr (minimal r hr fr)⟩
  · rintro ⟨hq, fq, minimal⟩
    exact ⟨hq, fq, fun r hr fr =>
      (kl_order_iff xs q r p (positive q hq) (positive r hr) hp fq fr).mp (minimal r hr fr)⟩

end Edition.LogOrder

#print axioms Edition.LogOrder.cut
#print axioms Edition.LogOrder.cut_mono
#print axioms Edition.LogOrder.separating_cut
#print axioms Edition.LogOrder.cut_order_iff
#print axioms Edition.LogOrder.cut_iff_lt_upper
#print axioms Edition.LogOrder.stream_order_iff
#print axioms Edition.LogOrder.scaled_cut_order_iff
#print axioms Edition.LogOrder.lowerCut
#print axioms Edition.LogOrder.bracket_cut_iff
#print axioms Edition.LogOrder.bit_order_iff
#print axioms Edition.LogOrder.kl_order_iff
#print axioms Edition.LogOrder.normalized_opt_iff
