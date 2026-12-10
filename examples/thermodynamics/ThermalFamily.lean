import Edition.RationalChain

/-! The finite thermal family on a common integer energy grid.
An additive comparison law selects the relative weights; no preparation,
mean energy, Gibbs law or numerical energy gaps are specified. -/
namespace ThermalFamily
open Edition.Optimization

def Same (x y : Ratio) : Prop :=
  x.numerator * y.denominator = y.numerator * x.denominator

def product (x y : Ratio) : Ratio :=
  ⟨x.numerator * y.numerator, x.denominator * y.denominator⟩

private theorem swap (a b c : Nat) : (a*b)*c = (a*c)*b := by
  rw [Edition.Arithmetic.mul_assoc, Nat.mul_comm b c, ← Edition.Arithmetic.mul_assoc]

theorem sameTrans {x y z : Ratio} (positive : 0 < y.denominator)
    (h : Same x y) (k : Same y z) : Same x z := by
  apply Nat.eq_of_mul_eq_mul_right positive
  calc
    (x.numerator*z.denominator)*y.denominator
        = (x.numerator*y.denominator)*z.denominator := swap _ _ _
    _ = (y.numerator*x.denominator)*z.denominator := congrArg (· * z.denominator) h
    _ = (y.numerator*z.denominator)*x.denominator := swap _ _ _
    _ = (z.numerator*y.denominator)*x.denominator := congrArg (· * x.denominator) k
    _ = (z.numerator*x.denominator)*y.denominator := swap _ _ _

theorem sameProduct {x y z t : Ratio} (h : Same x y) (k : Same z t) :
    Same (product x z) (product y t) := by
  change (x.numerator*z.numerator)*(y.denominator*t.denominator) =
    (y.numerator*t.numerator)*(x.denominator*z.denominator)
  rw [shuffle, h, k, ← shuffle]

def Coherent (r : Nat → Ratio) : Prop :=
  (∀ n, 0 < (r n).denominator) ∧ Same (r 0) ⟨1,1⟩ ∧
  ∀ n m, Same (r (n+m)) (product (r n) (r m))

theorem response_determined (r : Nat → Ratio) (coherent : Coherent r) (n : Nat) :
    Same (r n) ((r 1).power n) := by
  induction n with
  | zero => exact coherent.2.1
  | succ n ih =>
    apply sameTrans (y := product (r n) (r 1)) (Nat.mul_pos (coherent.1 n) (coherent.1 1))
    · exact coherent.2.2 n 1
    · exact sameProduct ih (show Same (r 1) (r 1) from rfl)

theorem every_rate_admitted (r : Ratio) (positive : 0 < r.denominator) :
    Coherent (fun n => r.power n) := by
  refine ⟨fun _ => Nat.pow_pos positive, rfl, ?_⟩
  intro n m
  change r.numerator^(n+m) * (r.denominator^n*r.denominator^m) =
    (r.numerator^n*r.numerator^m)*r.denominator^(n+m)
  rw [power_add, power_add]

/-- Integer weights on a common grid, with headroom measured down from its top. -/
def weight (ref a b e h : Nat) : Nat := ref * (a^e*b^h)

theorem combined_weight (r s a b e f h k : Nat) :
    weight (r*s) a b (e+f) (h+k) = weight r a b e h * weight s a b f k := by
  unfold weight
  rw [power_add, power_add, shuffle (a^e) (a^f) (b^h) (b^k), ← shuffle]

/-- Clearing the same denominator for every grade introduces no extra data. -/
theorem common_scale (ref a b e h top : Nat) (level : h + e = top) :
    weight ref a b e h * b^e = (ref*a^e)*b^top := by
  unfold weight
  rw [← Edition.Arithmetic.mul_assoc, Edition.Arithmetic.mul_assoc (ref*a^e),
      ← power_add, level]

/-- The zero-response endpoint keeps exactly the reference weight at the minimum. -/
theorem cold_ground (ref b h : Nat) : weight ref 0 b 0 h = ref * b^h := by
  unfold weight
  rw [Nat.pow_zero, Nat.one_mul]

theorem cold_excited (ref b n h : Nat) : weight ref 0 b (n+1) h = 0 := by
  unfold weight
  rw [Nat.zero_pow (Nat.zero_lt_succ n), Nat.zero_mul, Nat.mul_zero]

theorem warm_supported (ref a b e h : Nat) (hr : 0 < ref) (ha : 0 < a) (hb : 0 < b) :
    0 < weight ref a b e h :=
  Nat.mul_pos hr (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb))

section Finite
open Edition.RationalChain (RowTotal output output_total channel_data_processing)
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

/-- Ledger moment: a finite list of weighted source states. Repeated source
states are allowed; every row is read from the same transition. -/
def ledger (records : List (X × Nat)) (amount : X → Nat) : Nat :=
  match records with
  | [] => 0
  | (i, n) :: tail => n * amount i + ledger tail amount

/-- All input ledgers conserve mean energy iff each allowed source row does.
Both sides use the common denominator k, so this is exact integer accounting. -/
theorem energy_balance_iff (xs : List X) (energy : X → Nat) (K : X → X → Nat)
    (k : Nat) :
    (∀ records : List (X × Nat), (∀ a, a ∈ records → a.1 ∈ xs) →
      ledger records (fun i => weightedSum xs (K i) energy) =
      ledger records (fun i => k * energy i)) ↔
    ∀ i, i ∈ xs → weightedSum xs (K i) energy = k * energy i := by
  constructor
  · intro all i hi
    have u := all [(i, 1)] (fun a has => by
      cases has with
      | head => exact hi
      | tail _ h => exact nomatch h)
    simpa only [ledger, Nat.one_mul, Nat.add_zero] using u
  · intro all records
    induction records with
    | nil => intro; rfl
    | cons a tail ih =>
      obtain ⟨i, n⟩ := a
      intro h
      change n * weightedSum xs (K i) energy +
         ledger tail (fun i => weightedSum xs (K i) energy) =
         n * (k * energy i) + ledger tail (fun i => k * energy i)
      rw [all i (h (i,n) (.head _)), ih (fun a ha => h a (.tail _ ha))]

theorem free_energy_decreases [DecidableEq X]
    (xs : List X) (nonempty : 0 < xs.length) (q g : X → Nat)
    (K : X → X → Nat) (k : Nat) (row : RowTotal xs xs K k) (hk : 0 < k)
    (fixed : ∀ i, i ∈ xs → output xs g K i = k*g i) :
    (cost xs (output xs q K) g).below ((cost xs q g).power k) := by
  have h := channel_data_processing xs xs q g K k row hk nonempty
  rw [cost_reference_congr xs (output xs q K) (output xs g K) (fun i => k*g i) fixed] at h
  have p := reference_rescale_coordinates xs (output xs q K) g k
  change _ ≤ _ at h ⊢
  rw [p.1,p.2,mul_assoc] at h
  have perm (a b c : Nat) : a*(b*c) = b*(a*c) := by
    rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]
  rw [perm ((cost xs q g).power k).numerator] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hk)

theorem free_energy_iff [DecidableEq X]
    (xs : List X) (nonempty : 0 < xs.length) (g : X → Nat)
    (K : X → X → Nat) (k : Nat) (row : RowTotal xs xs K k) (hk : 0 < k)
    (hg : 0 < sumMass xs g) (full : ∀ i, i ∈ xs → 0 < g i) :
    (∀ q, (cost xs (output xs q K) g).below ((cost xs q g).power k)) ↔
    ∀ i, i ∈ xs → output xs g K i = k*g i := by
  constructor
  · intro all
    let w := output xs g K
    have wt : sumMass xs w = sumMass xs g*k := output_total _ _ _ _ _ row
    have hw : 0 < sumMass xs w := wt ▸ Nat.mul_pos hg hk
    have zero := (Edition.RationalGibbs.cost_eq_one_iff xs g g hg hg).mpr (fun _ _ => rfl)
    have fin := (cost_finite_iff xs g g hg).mpr (fun i hi _ => full i hi)
    have h := all g
    change (cost xs w g).numerator*(cost xs g g).denominator^k ≤
       (cost xs g g).numerator^k*(cost xs w g).denominator at h
    rw [←zero,Nat.mul_comm ((cost xs g g).denominator^k)] at h
    have upper := Nat.le_of_mul_le_mul_right h (Nat.pow_pos fin)
    have lower := Edition.RationalGibbs.cost_nonneg xs w g hw hg
    have e := (Edition.RationalGibbs.cost_eq_one_iff xs w g hw hg).mp
      (Nat.le_antisymm lower upper)
    intro i hi
    have c := e i hi
    rw [wt,Nat.mul_comm (g i),mul_assoc,Nat.mul_comm (w i)] at c
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq c) hg)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq c.symm) hg)
  · intro h q
    exact free_energy_decreases xs nonempty q g K k row hk h

/-- Use the factor selected by the marked comparison throughout, including
in the stationarity test. A spectrum is a parameter of the family. -/
theorem thermal_cascade [DecidableEq X]
    (r : Nat → Ratio) (hr : Coherent r) (positive : 0 < (r 1).numerator)
    (xs : List X) (nonempty : 0 < xs.length)
    (ref energy headroom : X → Nat) (top : Nat)
    (level : ∀ i, i ∈ xs → headroom i + energy i = top)
    (full : ∀ i, i ∈ xs → 0 < ref i)
    (K : X → X → Nat) (k : Nat) (row : RowTotal xs xs K k) (hk : 0 < k) :
    let g := fun i => weight (ref i) (r 1).numerator (r 1).denominator (energy i) (headroom i)
    (∀ n, Same (r n) ((r 1).power n)) ∧
    (∀ i, i ∈ xs → g i * (r 1).denominator^(energy i) =
      (ref i * (r 1).numerator^(energy i)) * (r 1).denominator^top) ∧
    ((∀ q, (cost xs (output xs q K) g).below ((cost xs q g).power k)) ↔
      ∀ i, i ∈ xs → output xs g K i = k * g i) ∧
    ((∀ records : List (X × Nat), (∀ a, a ∈ records → a.1 ∈ xs) →
        ledger records (fun i => weightedSum xs (K i) energy) =
        ledger records (fun i => k * energy i)) ↔
      ∀ i, i ∈ xs → weightedSum xs (K i) energy = k * energy i) := by
  let g := fun i => weight (ref i) (r 1).numerator (r 1).denominator (energy i) (headroom i)
  have hg : ∀ i, i ∈ xs → 0 < g i :=
    fun i hi => warm_supported _ _ _ _ _ (full i hi) positive (hr.1 1)
  have ht : 0 < sumMass xs g := by
    cases xs with
    | nil => exact False.elim ((Nat.lt_irrefl 0) nonempty)
    | cons i tail =>
      exact Nat.lt_of_lt_of_le (hg i (.head _)) (Nat.le_add_right ..)
  exact ⟨response_determined r hr, fun i hi => common_scale _ _ _ _ _ _ (level i hi),
    free_energy_iff xs nonempty g K k row hk ht hg,
    energy_balance_iff xs energy K k⟩

end Finite

#print axioms common_scale
#print axioms energy_balance_iff
#print axioms free_energy_iff
#print axioms thermal_cascade
#print axioms response_determined
#print axioms every_rate_admitted
#print axioms combined_weight
#print axioms cold_ground
#print axioms cold_excited
#print axioms warm_supported
end ThermalFamily
