import Edition.LogOrder
import Edition.RationalChain

set_option genInjectivity false

namespace Edition.RealKLExtension

open Edition.Optimization
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

def eventMass (xs : List X) (event : X → Bool) (q : X → Nat) : Nat :=
  sumMass xs (fun i => if event i then q i else 0)

def tilt (event : X → Bool) (p : X → Nat) (L : Nat) (i : X) : Nat :=
  if event i then p i * 2^L else p i

private theorem dist_right (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem swap_add (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c,
    Nat.add_assoc c b d, ← Nat.add_assoc a c]

private theorem switch_last (a b c : Nat) : (a*b)*c = (a*c)*b :=
  (mul_assoc a b c).trans
    ((congrArg (a*·) (Nat.mul_comm b c)).trans (mul_assoc a c b).symm)

theorem tilt_product (xs : List X) (event : X → Bool) (q p : X → Nat) (L : Nat) :
    weightProduct xs q (tilt event p L) =
      weightProduct xs q p * 2^(eventMass xs event q * L) := by
  induction xs with
  | nil =>
    change 1 = 1 * 2^(0*L)
    rw [Nat.zero_mul]
  | cons i xs ih =>
    change (tilt event p L i)^(q i) * weightProduct xs q (tilt event p L) =
      (p i ^ q i * weightProduct xs q p) *
        2^(((if event i then q i else 0) + eventMass xs event q) * L)
    cases e : event i with
    | false =>
      change (tilt event p L i)^(q i) * _ = _ * 2^((0+eventMass xs event q)*L)
      rw [tilt,e,ite_eq_right Bool.noConfusion,Nat.zero_add,ih,mul_assoc]
    | true =>
      change (tilt event p L i)^(q i) * _ = _ * 2^((q i+eventMass xs event q)*L)
      rw [tilt,e,ite_eq_left rfl,product_power,ih,dist_right,power_add]
      have ex : (2^L)^(q i) = 2^(q i*L) := by
        induction q i with
        | zero => rw [Nat.zero_mul]; rfl
        | succ n h => rw [Nat.pow_succ, h, Nat.succ_mul, power_add]
      rw [ex]
      exact shuffle _ _ _ _

theorem tilt_total_le (xs : List X) (event : X → Bool) (p : X → Nat) (L : Nat) :
    sumMass xs (tilt event p L) ≤ sumMass xs p + eventMass xs event p * 2^L := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    change (tilt event p L i) + _ ≤ (p i + sumMass xs p) +
      ((if event i then p i else 0) + eventMass xs event p)*2^L
    rw [dist_right, ← swap_add]
    apply Nat.add_le_add _ ih
    cases e : event i with
    | true =>
      rw [tilt,e,ite_eq_left rfl]
      exact Nat.le_add_left _ _
    | false =>
      change tilt event p L i ≤ p i + 0*2^L
      rw [tilt,e,ite_eq_right Bool.noConfusion,Nat.zero_mul,Nat.add_zero]
      exact Nat.le_refl _

private theorem total_tilt_positive (xs : List X) (event : X → Bool) (p : X → Nat)
    (L : Nat) (hp : 0 < sumMass xs p) : 0 < sumMass xs (tilt event p L) := by
  apply Nat.lt_of_lt_of_le hp
  clear hp
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    apply Nat.add_le_add _ ih
    cases e : event i with
    | true =>
      rw [tilt,e,ite_eq_left rfl]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
    | false =>
      rw [tilt,e,ite_eq_right Bool.noConfusion]
      exact Nat.le_refl _

/-- A likelihood tilt on any event gives a cut certificate for the actual
rational score, with one bit of allowance for the tilted normalizer. -/
theorem event_cut (xs : List X) (event : X → Bool) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite)
    (L b : Nat) (rare : eventMass xs event p * 2^L ≤ sumMass xs p)
    (charge : (b+1)*sumMass xs q < eventMass xs event q * L) :
    LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp hf) b 1 := by
  let N := sumMass xs q
  let M := sumMass xs p
  let d := (cost xs q p).denominator
  let a := (cost xs q p).numerator
  let s := eventMass xs event q * L
  have bound : sumMass xs (tilt event p L) ≤ M*2 := by
    have t := Nat.le_trans (tilt_total_le xs event p L) (Nat.add_le_add_left rare M)
    change _ ≤ M*1+M
    rw [Nat.mul_one]
    exact t
  have gibbs := RationalGibbs.cost_nonneg xs q (tilt event p L) hq
    (total_tilt_positive xs event p L hp)
  change weightProduct xs q (tilt event p L) * N^N ≤
    weightProduct xs q q * (sumMass xs (tilt event p L))^N at gibbs
  rw [tilt_product] at gibbs
  have estimate := Nat.le_trans gibbs
    (Nat.mul_le_mul_left (weightProduct xs q q) (Nat.pow_le_pow_left bound N))
  rw [product_power, ← mul_assoc (weightProduct xs q q) (M^N) (2^N),
    switch_last (weightProduct xs q p) (2^s) (N^N)] at estimate
  have exponential : d*2^s ≤ a*2^N := estimate
  have jump : (d*2^(b*N))*2^N < a*2^N := by
    rw [mul_assoc, ← power_add]
    have exponent : b*N+N < s := (Nat.succ_mul b N) ▸ charge
    let j := b*N+N
    have grow : 2^j < 2^(j+1) := by
      have h := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2)
        (Nat.pow_pos (by decide : 0 < 2) (n := j))
      rw [Nat.mul_one] at h
      exact h
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le grow
      (Nat.pow_le_pow_right (by decide : 0 < 2) exponent)) hf) exponential
  have strict : d*2^(b*N) < a := Nat.lt_of_not_ge fun h =>
    Nat.not_lt_of_ge (Nat.mul_le_mul_right _ h) jump
  apply (LogOrder.bracket_cut_iff _ _ hq b 1).mpr
  change d^1 * 2^(b*N) < a^1
  change (1*d) * 2^(b*N) < 1*a
  rw [Nat.one_mul, Nat.one_mul]
  exact strict

/-- Observable positive lower bound on the limiting mass of an event. -/
def PositiveLimit (xs : List X) (event : X → Bool) (q : Nat → X → Nat) : Prop :=
  ∃ d K : Nat, ∀ k, K ≤ k → sumMass xs (q k) ≤ eventMass xs event (q k)*d

/-- Observable convergence of this event's normalized mass to zero. -/
def NullLimit (xs : List X) (event : X → Bool) (p : Nat → X → Nat) : Prop :=
  ∀ h : Nat, ∃ K : Nat, ∀ k, K ≤ k → eventMass xs event (p k)*h ≤ sumMass xs (p k)

/-- Every finite rational bit threshold is eventually exceeded at a charged
reference-null event. Integer thresholds are cofinal in all finite bounds. -/
theorem unsupported_liminf (xs : List X) (event : X → Bool) (Q P : Nat → X → Nat)
    (hQ : ∀ k, 0 < sumMass xs (Q k)) (hP : ∀ k, 0 < sumMass xs (P k))
    (finite : ∀ k, (cost xs (Q k) (P k)).finite)
    (charged : PositiveLimit xs event Q) (null : NullLimit xs event P) (b : Nat) :
    ∃ K, ∀ k, K ≤ k →
      LogOrder.lowerCut (RationalKL.finiteValue xs (Q k) (P k) (hQ k) (hP k) (finite k)) b 1 := by
  obtain ⟨d,A,hA⟩ := charged
  let L := d*(b+2)
  obtain ⟨C,hC⟩ := null (2^L)
  refine ⟨A+C, fun k large => ?_⟩
  have q := hA k (Nat.le_trans (Nat.le_add_right A C) large)
  have p := hC k (Nat.le_trans (Nat.le_add_left C A) large)
  apply event_cut xs event (Q k) (P k) (hQ k) (hP k) (finite k) L b p
  have step := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (b+1)) (hQ k)
  have t := Nat.mul_le_mul_right (b+2) q
  rw [Nat.mul_comm (sumMass xs (Q k)) (b+2),mul_assoc] at t
  exact Nat.lt_of_lt_of_le step t


/-- Radius 1/j on normalized nonnegative fractions.  The formulas also make
sense at j=0, where the test is vacuous. -/
def CloseFraction (j a A b B : Nat) : Prop :=
  (a*B)*j ≤ (b*A)*j + A*B ∧ (b*A)*j ≤ (a*B)*j + A*B

/-- Testing the finitely supported simplex by event masses includes single
atoms, and permits a union of atoms to witness failure of domination. -/
def CloseLaw (xs : List X) (j : Nat) (q p : X → Nat) : Prop :=
  ∀ event : X → Bool, CloseFraction j (eventMass xs event q) (sumMass xs q)
    (eventMass xs event p) (sumMass xs p)

/-- A real simplex point is presented by positive-total rational histograms
Cauchy in normalized event mass. Zero cell counts are allowed. -/
structure LawName (xs : List X) where
  counts : Nat → X → Nat
  positive : ∀ k, 0 < sumMass xs (counts k)
  cauchy : ∀ j, ∃ K, ∀ s t, K ≤ s → K ≤ t → CloseLaw xs j (counts s) (counts t)

def Represents (xs : List X) (v : LawName xs) (paths : Nat → X → Nat) : Prop :=
  ∀ j, ∃ K, ∀ k, K ≤ k → CloseLaw xs j (v.counts k) (paths k)

private theorem fraction_positive_transfer {a A b B d : Nat} (hA : 0 < A) (ha : A ≤ a*d)
    (near : CloseFraction (d+d) a A b B) : B ≤ b*(d+d) := by
  have lower : A*B ≤ (a*B)*d := (switch_last a d B) ▸ Nat.mul_le_mul_right B ha
  have twice := Nat.le_trans (Nat.add_le_add lower lower) ((Nat.mul_add (a*B) d d) ▸ near.1)
  have bound : A*B ≤ (b*A)*(d+d) := Nat.le_of_not_lt fun contrary =>
    Nat.not_lt_of_ge twice (Nat.add_lt_add_right contrary (A*B))
  rw [switch_last b A (d+d), Nat.mul_comm (b*(d+d)) A] at bound
  exact Nat.le_of_mul_le_mul_left bound hA

private theorem fraction_null_transfer {a A b B h : Nat} (hA : 0 < A) (ha : a*(h+h) ≤ A)
    (near : CloseFraction (h+h) a A b B) : b*h ≤ B := by
  have lower : (a*B)*(h+h) ≤ A*B := (switch_last a (h+h) B) ▸ Nat.mul_le_mul_right B ha
  have twice := Nat.le_trans near.2 (Nat.add_le_add_right lower _)
  rw [Nat.mul_add] at twice
  have middle : (b*A)*h ≤ A*B := Nat.le_of_not_lt fun bad =>
    Nat.not_lt_of_ge twice (Nat.add_lt_add bad bad)
  rw [switch_last b A h,Nat.mul_comm (b*h) A] at middle
  exact Nat.le_of_mul_le_mul_left middle hA

theorem positive_represents (xs : List X) (v : LawName xs) {Q : Nat → X → Nat}
    (name : Represents xs v Q) (event : X → Bool) (charged : PositiveLimit xs event v.counts) :
    PositiveLimit xs event Q := by
  obtain ⟨d,C,dc⟩ := charged
  obtain ⟨T,ht⟩ := name (d+d)
  refine ⟨d+d,C+T,fun k hk => ?_⟩
  exact fraction_positive_transfer (v.positive k)
    (dc k (Nat.le_trans (Nat.le_add_right C T) hk))
    (ht k (Nat.le_trans (Nat.le_add_left T C) hk) event)

theorem null_represents (xs : List X) (v : LawName xs) {P : Nat → X → Nat}
    (name : Represents xs v P) (event : X → Bool) (null : NullLimit xs event v.counts) :
    NullLimit xs event P := by
  intro h
  obtain ⟨C,hc⟩ := null (h+h)
  obtain ⟨T,ht⟩ := name (h+h)
  exact ⟨C+T,fun k hk => fraction_null_transfer (v.positive k)
    (hc k (Nat.le_trans (Nat.le_add_right C T) hk))
    (ht k (Nat.le_trans (Nat.le_add_left T C) hk) event)⟩

theorem named_unsupported_liminf (xs : List X) (v w : LawName xs) (event : X → Bool)
    (charged : PositiveLimit xs event v.counts) (null : NullLimit xs event w.counts)
    (Q P : Nat → X → Nat) (cq : Represents xs v Q) (cp : Represents xs w P)
    (hQ : ∀ k, 0 < sumMass xs (Q k)) (hP : ∀ k, 0 < sumMass xs (P k))
    (finite : ∀ k, (cost xs (Q k) (P k)).finite) (b : Nat) :
    ∃ K, ∀ k, K ≤ k →
      LogOrder.lowerCut (RationalKL.finiteValue xs (Q k) (P k) (hQ k) (hP k) (finite k)) b 1 :=
  unsupported_liminf xs event Q P hQ hP finite (positive_represents xs v cq event charged)
    (null_represents xs w cp event null) b


/-- One positive pseudocount per atom after a freely chosen integer scaling. -/
def smooth (q : X → Nat) (scale : Nat) (i : X) : Nat := q i * scale + 1

private theorem smooth_mass (xs : List X) (q : X → Nat) (s : Nat) :
    sumMass xs (smooth q s) = sumMass xs q * s + xs.length := by
  induction xs with
  | nil => exact (Nat.zero_mul s).symm
  | cons i xs ih =>
    change (q i*s+1)+sumMass xs (smooth q s) = (q i+sumMass xs q)*s+(xs.length+1)
    rw [ih,dist_right,swap_add (q i*s) 1, Nat.add_comm 1]

private theorem event_smooth_mass (xs : List X) (event : X → Bool) (q : X → Nat) (s : Nat) :
    eventMass xs event (smooth q s) = eventMass xs event q * s +
      eventMass xs event (fun _ => 1) := by
  induction xs with
  | nil => exact (Nat.zero_mul s).symm
  | cons i xs ih =>
    change (if event i then q i*s+1 else 0)+eventMass xs event (smooth q s) =
      ((if event i then q i else 0) + eventMass xs event q)*s +
      ((if event i then 1 else 0) + eventMass xs event (fun _ => 1))
    rw [ih,dist_right]
    cases event i with
    | true => exact swap_add _ _ _ _
    | false =>
      change 0 + _ = (0*s + _) + (0 + _)
      rw [Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.zero_add]

theorem event_le_total (xs : List X) (event : X → Bool) (q : X → Nat) :
    eventMass xs event q ≤ sumMass xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    apply Nat.add_le_add _ ih
    change (if event i then q i else 0) ≤ q i
    cases event i with
    | false => exact Nat.zero_le _
    | true => exact Nat.le_refl _

private theorem event_size (xs : List X) (event : X → Bool) :
    eventMass xs event (fun _ => 1) ≤ xs.length :=
  (counting_reference_total xs) ▸ event_le_total xs event (fun _ => 1)

private theorem pseudocount_error {A a U u s j : Nat} (hA : 0 < A)
    (ha : a ≤ A) (hu : u ≤ U) (scale : j*U ≤ s) :
    CloseFraction j a A (a*s+u) (A*s+U) := by
  let B := A*s+U
  have sB : s ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left s hA) (Nat.le_add_right _ _)
  have maxError := Nat.mul_le_mul_left A (Nat.le_trans scale sB)
  have e₁ : (a*U)*j ≤ A*B := by
    rw [mul_assoc, Nat.mul_comm U j]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ha) maxError
  have e₂ : (u*A)*j ≤ A*B := by
    rw [Nat.mul_comm u A, mul_assoc,Nat.mul_comm u j]
    exact Nat.le_trans (Nat.mul_le_mul_left A (Nat.mul_le_mul_left j hu)) maxError
  have bound (c u v : Nat) (h : u ≤ A*B) : c+u ≤ (c+v)+A*B :=
    (Nat.add_assoc c v (A*B)).symm ▸ Nat.add_le_add_left (Nat.le_trans h (Nat.le_add_left _ v)) c
  unfold CloseFraction
  rw [Nat.mul_add a,dist_right (a*s) u A]
  rw [dist_right,dist_right,← mul_assoc a A s,switch_last a s A]
  exact ⟨bound _ _ _ e₁,bound _ _ _ e₂⟩

def positivePath (xs : List X) (v : LawName xs) (k : Nat) : X → Nat :=
  smooth (v.counts k) ((k+1)*xs.length)

theorem path_positive (xs : List X) (v : LawName xs) (k : Nat) (i : X) :
    0 < positivePath xs v k i := Nat.zero_lt_succ _

private theorem length_pos_of_total (xs : List X) (q : X → Nat) (hq : 0 < sumMass xs q) :
    0 < xs.length := by
  cases xs with
  | nil => exact hq
  | cons i xs => exact Nat.zero_lt_succ _

theorem path_total_positive (xs : List X) (v : LawName xs) (k : Nat) :
    0 < sumMass xs (positivePath xs v k) := by
  unfold positivePath
  rw [smooth_mass]
  exact Nat.lt_of_lt_of_le (length_pos_of_total xs _ (v.positive k)) (Nat.le_add_left _ _)

theorem path_represents (xs : List X) (v : LawName xs) : Represents xs v (positivePath xs v) := by
  intro j
  refine ⟨j,fun k hk event => ?_⟩
  unfold positivePath
  rw [event_smooth_mass,smooth_mass]
  exact pseudocount_error (v.positive k) (event_le_total xs event _) (event_size xs event)
    (Nat.mul_le_mul_right _ (Nat.le_trans hk (Nat.le_succ k)))

/-- An actual recovery path through strictly positive rational histograms for
every real diagonal point, with a uniform cost computation at every precision. -/
theorem diagonal_recovery (xs : List X) (v : LawName xs) :
    Represents xs v (positivePath xs v) ∧
    (∀ k i, 0 < positivePath xs v k i) ∧
    ∀ k, ∃ (value : RationalKL.BitValue),
      RationalKL.evaluate xs (positivePath xs v k) (positivePath xs v k)
        (path_total_positive xs v k) (path_total_positive xs v k) = some value ∧
      ∀ j, value.stream.numerator j = 0 := by
  refine ⟨path_represents xs v,path_positive xs v,fun k => ?_⟩
  let q := positivePath xs v k
  have hp := path_total_positive xs v k
  have hf := (cost_finite_iff xs q q hp).mpr (fun _ _ pos => pos)
  exact ⟨RationalKL.finiteValue xs q q hp hp hf,dite_eq_left hf,
    RationalKL.same_law_zero_stream xs q q hp hp hf (fun _ _ => rfl)⟩


open Edition.RationalChain (grid joint joint_total RowTotal)
universe v
variable {Y : Type v}

private theorem pow_comp (a n k : Nat) : (a^n)^k = a^(n*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]

/-- At any rational pair, refining both marginals with the same conditional
law leaves every rational cut of the actual normalized bit values equal. -/
theorem shared_rows_cuts (xs : List X) (ys : List Y) (q p : X → Nat)
    (r : X → Y → Nat) (k : Nat) (rows : RowTotal xs ys r k)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite)
    (jq : 0 < sumMass (grid xs ys) (joint q r)) (jp : 0 < sumMass (grid xs ys) (joint p r))
    (jf : (cost (grid xs ys) (joint q r) (joint p r)).finite) (m n : Nat) :
    LogOrder.lowerCut (RationalKL.finiteValue (grid xs ys) (joint q r) (joint p r) jq jp jf) m n ↔
      LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp hf) m n := by
  let N := sumMass xs q
  let J := sumMass (grid xs ys) (joint q r)
  let a := RationalKL.reciprocal (grid xs ys) (joint q r) (joint p r) jq jp jf
  let b := RationalKL.reciprocal xs q p hq hp hf
  have equality : a.den^N*b.num^J = b.den^J*a.num^N := by
    change (cost (grid xs ys) (joint q r) (joint p r)).numerator^N *
      (cost xs q p).denominator^(sumMass (grid xs ys) (joint q r)) =
      (cost xs q p).numerator^(sumMass (grid xs ys) (joint q r)) *
      (cost (grid xs ys) (joint q r) (joint p r)).denominator^N
    rw [RationalChain.chain xs ys q p r r k k rows rows, joint_total xs ys q r k rows]
    let F := (RationalChain.rowFactor xs ys q r r).numerator
    change (b.den^k*F)^N*b.num^(N*k) = b.den^(N*k)*(b.num^k*F)^N
    rw [product_power,product_power,pow_comp,pow_comp,Nat.mul_comm k N]
    exact (switch_last _ _ _).trans (mul_assoc _ _ _)
  exact ⟨(LogOrder.bit_order_iff a b J N jq hq).mpr (Nat.le_of_eq equality) m n,
    (LogOrder.bit_order_iff b a N J hq jq).mpr (Nat.le_of_eq equality.symm) m n⟩

def tensor (q : X → Nat) (w : Y → Nat) : X × Y → Nat := joint q (fun _ => w)

private theorem tensor_total (xs : List X) (ys : List Y) (q : X → Nat) (w : Y → Nat) :
    sumMass (grid xs ys) (tensor q w) = sumMass xs q * sumMass ys w :=
  joint_total xs ys q (fun _ => w) _ (fun _ _ => rfl)

private theorem sum_congr (xs : List X) (a b : X → Nat) (e : ∀ i, a i = b i) :
    sumMass xs a = sumMass xs b := by
  induction xs with
  | nil => rfl
  | cons i t ih => exact (congrArg (· + sumMass t a) (e i)).trans (congrArg (b i+·) ih)

private theorem tensor_event (xs : List X) (ys : List Y) (q : X → Nat) (w : Y → Nat)
    (event : X × Y → Bool) : eventMass (grid xs ys) event (tensor q w) =
      sumMass xs (fun i => q i * eventMass ys (fun y => event (i,y)) w) := by
  unfold eventMass
  rw [RationalChain.total_from_marginal]
  apply sum_congr
  intro i
  unfold RationalChain.marginal
  refine (sum_congr ys _ (fun j => q i*(if event (i,j) then w j else 0)) ?_).trans
    (mass_rescale ys _ (q i))
  intro j
  change (if event (i,j) then q i*w j else 0) = q i*(if event (i,j) then w j else 0)
  cases event (i,j) <;> rfl

private theorem weighted_test (xs : List X) (q a b : X → Nat) (R S j : Nat)
    (cell : ∀ i, (a i*S)*j ≤ (b i*R)*j+R*S) :
    (sumMass xs (fun i => q i*a i)*S)*j ≤ (sumMass xs (fun i => q i*b i)*R)*j +
      sumMass xs q*(R*S) := by
  induction xs with
  | nil =>
    change 0*S*j ≤ _
    rw [Nat.zero_mul,Nat.zero_mul]
    exact Nat.zero_le _
  | cons i xs ih =>
    have hi := Nat.mul_le_mul_left (q i) (cell i)
    rw [Nat.mul_add, ←mul_assoc (q i) (a i*S) j, ←mul_assoc (q i) (b i*R) j,
      ←mul_assoc (q i) (a i) S, ←mul_assoc (q i) (b i) R] at hi
    have both := Nat.add_le_add hi ih
    rw [swap_add] at both
    change ((q i*a i+_)*S)*j ≤ ((q i*b i+_)*R)*j+(q i+_)*(R*S)
    simp only [dist_right]
    exact both

private theorem times_denominator (a N S j : Nat) : (a*(N*S))*j = (a*S*j)*N := by
  rw [Nat.mul_comm N S, ←mul_assoc a S N, switch_last (a*S) N j]

private theorem lift_weighted_test {a b N R S j : Nat}
    (h : (a*S)*j ≤ (b*R)*j + N*(R*S)) :
    (a*(N*S))*j ≤ (b*(N*R))*j + (N*R)*(N*S) := by
  have e : (N*(R*S))*N = (N*R)*(N*S) := by
    rw [←mul_assoc N R S,mul_assoc (N*R) S N,Nat.mul_comm S N]
  rw [times_denominator,times_denominator, ←e, ←dist_right]
  exact Nat.mul_le_mul_right N h

theorem tensor_close (xs : List X) (ys : List Y) (q : X → Nat) {r s : Y → Nat} {j : Nat}
    (close : CloseLaw ys j r s) : CloseLaw (grid xs ys) j (tensor q r) (tensor q s) := by
  intro E
  rw [tensor_event,tensor_event,tensor_total,tensor_total]
  let a i := eventMass ys (fun y => E (i,y)) r
  let b i := eventMass ys (fun y => E (i,y)) s
  let R := sumMass ys r
  let S := sumMass ys s
  constructor
  · exact lift_weighted_test (weighted_test xs q a b R S j (fun i => (close (fun y => E (i,y))).1))
  · have h := weighted_test xs q b a S R j (fun i =>
      (Nat.mul_comm R S) ▸ (close (fun y => E (i,y))).2)
    have t := lift_weighted_test h
    rw [Nat.mul_comm (sumMass xs q*S) (sumMass xs q*R)] at t
    exact t

def tensorName (xs : List X) (ys : List Y) (q : X → Nat) (hq : 0 < sumMass xs q)
    (w : LawName ys) : LawName (grid xs ys) where
  counts k := tensor q (w.counts k)
  positive k := (tensor_total xs ys q (w.counts k)).symm ▸ Nat.mul_pos hq (w.positive k)
  cauchy j := by
    obtain ⟨K,h⟩ := w.cauchy j
    exact ⟨K,fun s t hs ht => tensor_close xs ys q (h s t hs ht)⟩

theorem tensor_represents (xs : List X) (ys : List Y) (q : X → Nat) (hq : 0 < sumMass xs q)
    (w : LawName ys) : Represents (grid xs ys) (tensorName xs ys q hq w)
      (fun k => tensor q (positivePath ys w k)) := by
  intro j
  obtain ⟨K,h⟩ := path_represents ys w j
  exact ⟨K,fun k hk => tensor_close xs ys q (h k hk)⟩

/-- A concrete off-diagonal recovery family, with arbitrary real common
ancillary law and every supported rational marginal pair. -/
theorem shared_factor_recovery (xs : List X) (ys : List Y) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite)
    (w : LawName ys) :
    Represents (grid xs ys) (tensorName xs ys q hq w) (fun k => tensor q (positivePath ys w k)) ∧
    Represents (grid xs ys) (tensorName xs ys p hp w) (fun k => tensor p (positivePath ys w k)) ∧
    ∀ k, ∃ jq jp jf, ∀ m n,
      LogOrder.lowerCut (RationalKL.finiteValue (grid xs ys) (tensor q (positivePath ys w k))
        (tensor p (positivePath ys w k)) jq jp jf) m n ↔
        LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp hf) m n := by
  refine ⟨tensor_represents xs ys q hq w,tensor_represents xs ys p hp w,fun k => ?_⟩
  let r := positivePath ys w k
  let K := sumMass ys r
  have hk : 0 < K := path_total_positive ys w k
  have jq := (tensor_total xs ys q r).symm ▸ Nat.mul_pos hq hk
  have jp := (tensor_total xs ys p r).symm ▸ Nat.mul_pos hp hk
  have support := (RationalChain.joint_supported_iff xs ys q p (fun _ => r) (fun _ => r)
    K K (fun _ _ => rfl) (fun _ _ => rfl) hq hk).mpr
    ⟨(cost_finite_iff xs q p hq).mp hf,fun _ _ _ _ _ pos => pos⟩
  exact ⟨jq,jp,(cost_finite_iff _ _ _ jq).mpr support,
    shared_rows_cuts xs ys q p (fun _ => r) K (fun _ _ => rfl) hq hp hf jq jp _⟩


def constantName (xs : List X) (q : X → Nat) (h : 0 < sumMass xs q) : LawName xs where
  counts _ := q
  positive _ := h
  cauchy _ := ⟨0,fun _ _ _ _ _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

namespace DoubleZero

def atoms : List Bool := [false,true]
def dirac : Bool → Nat | false => 1 | true => 0
def bulk (s : Nat) : Bool → Nat | false => s | true => 1

private theorem bulk_total (s : Nat) : sumMass atoms (bulk s) = s+1 := rfl

private theorem near_dirac (j s : Nat) (h : j ≤ s+1) :
    CloseLaw atoms j dirac (bulk s) := by
  intro E
  change CloseFraction j ((if E false then 1 else 0)+((if E true then 0 else 0)+0)) 1
    ((if E false then s else 0)+((if E true then 1 else 0)+0)) (s+1)
  cases f : E false <;> cases t : E true
  · change CloseFraction j 0 1 0 (s+1)
    unfold CloseFraction
    rw [Nat.zero_mul,Nat.zero_mul,Nat.one_mul,Nat.zero_add]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · change CloseFraction j 0 1 1 (s+1)
    unfold CloseFraction
    rw [Nat.zero_mul,Nat.zero_mul,Nat.one_mul,Nat.one_mul,Nat.zero_add]
    exact ⟨Nat.zero_le _,h⟩
  · change CloseFraction j 1 1 s (s+1)
    unfold CloseFraction
    rw [Nat.one_mul,Nat.mul_one,Nat.succ_mul]
    exact ⟨Nat.add_le_add_left h _,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
  · change CloseFraction j 1 1 (s+1) (s+1)
    unfold CloseFraction
    rw [Nat.one_mul,Nat.mul_one]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

def Q (k : Nat) : Bool → Nat := bulk (k+1)
def P (k : Nat) : Bool → Nat := bulk (2^(4*(k+2)))

/-- Both positive paths tend to the same boundary point. A double zero alone
places no upper bound on the divergence along an arbitrary approximation. -/
theorem same_limit : Represents atoms (constantName atoms dirac (by decide)) Q ∧
    Represents atoms (constantName atoms dirac (by decide)) P := by
  constructor
  · exact fun j => ⟨j,fun k hk => near_dirac j (k+1) (Nat.le_trans hk (Nat.le_trans
      (Nat.le_succ k) (Nat.le_succ (k+1))))⟩
  · intro j
    refine ⟨j,fun k hk => near_dirac j _ ?_⟩
    have b : k ≤ 4*(k+2) := Nat.le_trans (Nat.le_add_right k 2)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
    exact Nat.le_trans (Nat.le_trans hk b) (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_succ _))

theorem two_bit_spike (k : Nat) :
    ∃ hq hp hf, LogOrder.lowerCut (RationalKL.finiteValue atoms (Q k) (P k) hq hp hf) 2 1 := by
  have hq : 0 < sumMass atoms (Q k) := Nat.zero_lt_succ _
  have hp : 0 < sumMass atoms (P k) := Nat.zero_lt_succ _
  have hf : (cost atoms (Q k) (P k)).finite :=
    (cost_finite_iff _ _ _ hq).mpr (fun i _ _ => by
      cases i with
      | false => exact Nat.pow_pos (by decide)
      | true => exact Nat.zero_lt_one)
  refine ⟨hq,hp,hf,event_cut atoms id _ _ hq hp hf (4*(k+2)) 2 ?_ ?_⟩
  · change 1*2^(4*(k+2)) ≤ 2^(4*(k+2))+1
    rw [Nat.one_mul]
    exact Nat.le_succ _
  · change 3*(k+2) < 1*(4*(k+2))
    rw [Nat.one_mul]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.zero_lt_succ _)

end DoubleZero

#print axioms eventMass
#print axioms tilt
#print axioms tilt_product
#print axioms tilt_total_le
#print axioms event_cut
#print axioms PositiveLimit
#print axioms NullLimit
#print axioms unsupported_liminf
#print axioms CloseFraction
#print axioms CloseLaw
#print axioms LawName
#print axioms Represents
#print axioms positive_represents
#print axioms null_represents
#print axioms named_unsupported_liminf
#print axioms smooth
#print axioms event_le_total
#print axioms positivePath
#print axioms path_positive
#print axioms path_total_positive
#print axioms path_represents
#print axioms diagonal_recovery
#print axioms shared_rows_cuts
#print axioms tensor
#print axioms tensor_close
#print axioms tensorName
#print axioms tensor_represents
#print axioms shared_factor_recovery
#print axioms constantName
#print axioms DoubleZero.atoms
#print axioms DoubleZero.dirac
#print axioms DoubleZero.bulk
#print axioms DoubleZero.Q
#print axioms DoubleZero.P
#print axioms DoubleZero.same_limit
#print axioms DoubleZero.two_bit_spike

end Edition.RealKLExtension
