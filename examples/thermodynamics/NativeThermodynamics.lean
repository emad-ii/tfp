import Edition.RationalChain
import Edition.LogOrder
set_option genInjectivity false

/-! An exact two-energy-level example. All probabilities are represented by
natural counts. No real logarithm, derivative or limiting operator is used. -/
namespace NativeThermodynamics
open Edition.Optimization
open Edition.RationalChain (RowTotal output output_total channel_data_processing)
open Edition.Arithmetic (mul_assoc)

private theorem cancelAdd {x y : Nat} (k : Nat) (h : x+k=y+k) : x=y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

private theorem powerOne (a : Nat) : a^1=a := Nat.one_mul a

private theorem swapMul (a b c : Nat) : a*(b*c)=b*(a*c) :=
  (mul_assoc a b c).symm.trans ((congrArg (·*c) (Nat.mul_comm a b)).trans (mul_assoc b a c))

private theorem addMul (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm ..).trans ((Nat.mul_add ..).trans
    ((congrArg (· + c*b) (Nat.mul_comm c a)).trans
      (congrArg (a*c + ·) (Nat.mul_comm c b))))

def levels : List Bool := [false, true]
def chart (ground excited : Nat) : Bool → Nat
  | false => ground
  | true => excited

theorem total (q : Bool → Nat) : sumMass levels q = q false + q true := by
  change q false + (q true + 0) = _
  rw [Nat.add_zero]

/-- Retaining the mean of the report E(false)=0,E(true)=1, after normalization. -/
def MeanFibre (prep q : Bool → Nat) : Prop :=
  0 < sumMass levels q ∧
    sumMass levels prep * q true = sumMass levels q * prep true

theorem mean_determines_law (prep q : Bool → Nat) (hp : 0 < sumMass levels prep) :
    MeanFibre prep q ↔ sameLaw levels q prep := by
  constructor
  · intro ⟨hq, h⟩
    refine ⟨hq, hp, fun i _ => ?_⟩
    cases i
    · let P := sumMass levels prep
      let Q := sumMass levels q
      have prod : P*(q false + q true) = Q*(prep false + prep true) :=
        (congrArg (P * ·) (total q).symm).trans
          ((Nat.mul_comm P Q).trans (congrArg (Q * ·) (total prep)))
      have split := (Nat.mul_add P (q false) (q true)).symm.trans
        (prod.trans (Nat.mul_add Q (prep false) (prep true)))
      exact cancelAdd _ (split.trans (congrArg (Q*prep false + ·) h.symm))
    · exact h
  · intro ⟨hq, _, h⟩
    exact ⟨hq, h true (.tail _ (.head _))⟩

private theorem same_order (q r ref : Bool → Nat) (h : sameLaw levels q r) :
    perMassBelow levels q r (cost levels q ref) (cost levels r ref) := by
  let R := sumMass levels r
  let Q := sumMass levels q
  have lo : R*q false = Q*r false := h.2.2 false (.head _)
  have hi : R*q true = Q*r true := h.2.2 true (.tail _ (.head _))
  have equ : cost levels (fun i => R*q i) ref = cost levels (fun i => Q*r i) ref := by
    dsimp only [cost,levels,sumMass,weightProduct]
    rw [lo,hi]
  have et : sumMass levels (fun i => R*q i) = sumMass levels (fun i => Q*r i) := by
    rw [total,total,lo,hi]
  have weakRefl : perMassBelow levels r r (cost levels r ref) (cost levels r ref) := Nat.le_refl _
  have rr := (normalized_candidate_order levels r r ref Q h.1).mpr weakRefl
  apply (normalized_candidate_order levels q r ref R h.2.1).mp
  change Ratio.below ((cost levels (fun i => R*q i) ref).power (sumMass levels r))
    ((cost levels r ref).power (sumMass levels (fun i => R*q i)))
  rw [equ,et]
  exact rr

theorem exact_equilibrium (ref prep q : Bool → Nat)
    (full : ∀ i, 0<ref i) (hp : 0<sumMass levels prep) :
    NormalizedOpt levels ref (MeanFibre prep) q ↔ sameLaw levels q prep := by
  constructor
  · intro h
    exact (mean_determines_law prep q hp).mp h.1
  · intro h
    refine ⟨(mean_determines_law prep q hp).mpr h,
      (cost_finite_iff levels q ref h.1).mpr (fun i _ _ => full i), ?_⟩
    intro r hr _
    have both := (mean_determines_law prep r hp).mp hr
    apply same_order q r ref
    refine ⟨h.1,both.1,?_⟩
    intro i hi
    have p₁ := h.2.2 i hi
    have p₂ := both.2.2 i hi
    have e : sumMass levels prep*(sumMass levels r*q i) =
        sumMass levels prep*(sumMass levels q*r i) := by
      rw [swapMul (sumMass levels prep) (sumMass levels r),p₁,
        swapMul (sumMass levels r) (sumMass levels q),←p₂,
        swapMul (sumMass levels q) (sumMass levels prep)]
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) hp)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) hp)

/-- The inverse-temperature coordinate is exp(beta): the reference odds
divided by the observed odds, for a unit energy gap. No beta is supplied. -/
def hotOdds (ref prep : Bool → Nat) : Nat := ref true * prep false
def coldOdds (ref prep : Bool → Nat) : Nat := ref false * prep true

def gibbs (ref : Bool → Nat) (a b : Nat) : Bool → Nat :=
  chart (ref false*a) (ref true*b)

theorem gibbs_from_report (ref prep : Bool → Nat)
    (rg : 0 < ref false) (re : 0 < ref true) (pg : 0 < prep false) (_pe : 0 < prep true) :
    MeanFibre prep (gibbs ref (hotOdds ref prep) (coldOdds ref prep)) := by
  have r (i : Bool) : gibbs ref (hotOdds ref prep) (coldOdds ref prep) i =
      (ref false*ref true)*prep i := by
    cases i
    · exact (mul_assoc ..).symm
    · change ref true*(ref false*prep true) = _
      rw [←mul_assoc,Nat.mul_comm (ref true)]
  have h (i : Bool) : gibbs ref (hotOdds ref prep) (coldOdds ref prep) i =
      (ref false*ref true)*prep i := r i
  have t : sumMass levels (gibbs ref (hotOdds ref prep) (coldOdds ref prep)) =
      (ref false*ref true)*sumMass levels prep := by
    rw [total, h false, h true, ←Nat.mul_add, ←total]
  have prepPos : 0 < sumMass levels prep := by
    rw [total]; exact Nat.lt_of_lt_of_le pg (Nat.le_add_right ..)
  refine ⟨t ▸ Nat.mul_pos (Nat.mul_pos rg re) prepPos, ?_⟩
  rw [h true,t,←mul_assoc, Nat.mul_comm (sumMass levels prep) (ref false * ref true),mul_assoc]

/-- A positive parameter pair reaches the preparation mean exactly
when it represents the determined ratio. -/
theorem inverse_temperature_unique (ref prep : Bool → Nat)
    (rg : 0<ref false) (a b : Nat) (ha : 0<a) :
    MeanFibre prep (gibbs ref a b) ↔ coldOdds ref prep*a = hotOdds ref prep*b := by
  have gp : 0 < sumMass levels (gibbs ref a b) := by
    rw [total]; exact Nat.lt_of_lt_of_le (Nat.mul_pos rg ha) (Nat.le_add_right ..)
  let left := sumMass levels prep * gibbs ref a b true
  let right := sumMass levels (gibbs ref a b) * prep true
  let common := (ref true*b)*prep true
  have l : left = hotOdds ref prep*b + common := by
    dsimp only [left,hotOdds,gibbs,chart,common]
    rw [total,addMul,swapMul (prep false) (ref true),←mul_assoc,
      Nat.mul_comm (prep true) (ref true*b)]
  have r : right = coldOdds ref prep*a + common := by
    dsimp only [right,coldOdds,gibbs,chart,common]
    rw [total,addMul]
    change ((ref false*a)*prep true) + common = ((ref false*prep true)*a) + common
    exact congrArg (· + common) ((mul_assoc ..).trans
      ((congrArg (ref false * ·) (Nat.mul_comm a (prep true))).trans (mul_assoc ..).symm))
  exact ⟨fun h => (cancelAdd common (l.symm.trans (h.2.trans r))).symm,
    fun h => ⟨gp,l.trans ((congrArg (·+common) h.symm).trans r.symm)⟩⟩

/-- Zeroth law: the same positive odds multiplier factors on the product
with additive unit-gap energies and a product reference. -/
theorem product_equilibrium (r s : Bool → Nat) (a b : Nat) (i j : Bool) :
    gibbs r a b i * gibbs s a b j = (r i*s j) *
      (a ^ ((if i then 0 else 1)+(if j then 0 else 1)) *
       b ^ ((if i then 1 else 0)+(if j then 1 else 0))) := by
  cases i <;> cases j
  · change (r false*a)*(s false*a) = (r false*s false)*(a^2*1)
    rw [shuffle,Nat.mul_one,Nat.pow_succ,powerOne]
  · change (r false*a)*(s true*b) = (r false*s true)*(a^1*b^1)
    rw [shuffle,powerOne,powerOne]
  · change (r true*b)*(s false*a) = (r true*s false)*(a^1*b^1)
    rw [shuffle,powerOne,powerOne,Nat.mul_comm b a]
  · change (r true*b)*(s true*b) = (r true*s true)*(1*b^2)
    rw [shuffle,Nat.one_mul,Nat.pow_succ,powerOne]

/-- First law: count the ground-to-excited and excited-to-ground flows
at the same scale. This is an exact balance, not a claim that any chosen
channel conserves energy. -/
theorem energy_balance (q : Bool → Nat) (K : Bool → Bool → Nat) (k : Nat)
    (row : RowTotal levels levels K k) :
    k * q true + q false*K false true =
      output levels q K true + q true*K true false := by
  have h := row true (List.Mem.tail _ (List.Mem.head _))
  rw [total] at h
  change k*q true + q false*K false true =
    (q false*K false true + (q true*K true true + 0)) + q true*K true false
  rw [Nat.add_zero,←h,Nat.mul_comm (K true false+K true true),Nat.mul_add]
  calc
    _ = q false*K false true + (q true*K true false + q true*K true true) := Nat.add_comm ..
    _ = q false*K false true + (q true*K true true + q true*K true false) :=
      congrArg (_ + ·) (Nat.add_comm ..)
    _ = _ := (Nat.add_assoc ..).symm

theorem isolated_iff (K : Bool → Bool → Nat) (k : Nat)
    (row : RowTotal levels levels K k) :
    (∀ q, output levels q K true = k*q true) ↔
    K false true = 0 ∧ K true false = 0 := by
  constructor
  · intro h
    have a := h (chart 1 0)
    have b := h (chart 0 1)
    simp only [output, levels, sumMass, chart, Nat.one_mul, Nat.zero_mul,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one] at a b
    have t := row true (List.Mem.tail _ (List.Mem.head _))
    rw [total,b] at t
    exact ⟨a, cancelAdd k (t.trans (Nat.zero_add k).symm)⟩
  · intro h q
    have b := energy_balance q K k row
    rw [h.1,h.2,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at b
    exact b.symm

/-- Second law forward: exact per-particle KL order under any rational
Markov channel preserving the equilibrium counts up to the row scale. -/
theorem free_energy_decreases (q g : Bool → Nat) (K : Bool → Bool → Nat) (k : Nat)
    (row : RowTotal levels levels K k) (hk : 0<k)
    (fixed : ∀ i, output levels g K i = k*g i) :
    (cost levels (output levels q K) g).below ((cost levels q g).power k) := by
  have h := channel_data_processing levels levels q g K k row hk (by decide)
  have e := cost_reference_congr levels (output levels q K) (output levels g K)
    (fun i => k*g i) (fun i _ => fixed i)
  rw [e] at h
  have p := reference_rescale_coordinates levels (output levels q K) g k
  change _ ≤ _ at h ⊢
  rw [p.1,p.2,mul_assoc,swapMul ((cost levels q g).power k).numerator] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hk)

/-- The reverse implication tests the equilibrium itself. A nonstationary
equilibrium would leave its zero-KL state and gain positive free energy. -/
theorem free_energy_iff (g : Bool → Nat) (K : Bool → Bool → Nat) (k : Nat)
    (row : RowTotal levels levels K k) (hk : 0<k) (full : ∀ i, 0<g i) :
    (∀ q, (cost levels (output levels q K) g).below ((cost levels q g).power k)) ↔
    ∀ i, output levels g K i=k*g i := by
  constructor
  · intro all
    let w := output levels g K
    have hg : 0<sumMass levels g := by
      rw [total]
      exact Nat.lt_of_lt_of_le (full false) (Nat.le_add_right ..)
    have wt : sumMass levels w = sumMass levels g*k := output_total _ _ _ _ _ row
    have hw : 0<sumMass levels w := wt ▸ Nat.mul_pos hg hk
    have zero := (Edition.RationalGibbs.cost_eq_one_iff levels g g hg hg).mpr (fun _ _ => rfl)
    have fin := (cost_finite_iff levels g g hg).mpr (fun i _ _ => full i)
    have h := all g
    change (cost levels w g).numerator*(cost levels g g).denominator^k ≤
       (cost levels g g).numerator^k*(cost levels w g).denominator at h
    rw [←zero,Nat.mul_comm ((cost levels g g).denominator^k)] at h
    have upper := Nat.le_of_mul_le_mul_right h (Nat.pow_pos fin)
    have lower := Edition.RationalGibbs.cost_nonneg levels w g hw hg
    have e := (Edition.RationalGibbs.cost_eq_one_iff levels w g hw hg).mp
      (Nat.le_antisymm lower upper)
    intro i
    have c := e i (by cases i; exact .head _; exact .tail _ (.head _))
    rw [wt,Nat.mul_comm (g i),mul_assoc,Nat.mul_comm (w i)] at c
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq c) hg)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq c.symm) hg)
  · intro h q
    exact free_energy_decreases q g K k row hk h

/-- Third law: doubling the ground odds at each stage makes the excited
weight at most its initial numerator divided by 2^n times ground weight.
Every finite stage still has positive excited weight. -/
theorem cooling (g e : Nat) (hg : 0<g) (he : 0<e) (n : Nat) :
    let q := chart (g*2^n) e
    0 < g*2^n ∧ 0 < q true ∧
    q true * (g*2^n) ≤ e * sumMass levels q ∧
    q true * (g*n) ≤ e * sumMass levels q := by
  dsimp only
  change 0 < g*2^n ∧ 0 < e ∧ e*(g*2^n) ≤ _ ∧ e*(g*n) ≤ _
  rw [total]
  change 0 < g*2^n ∧ 0 < e ∧ e*(g*2^n) ≤ e*(g*2^n+e) ∧ e*(g*n) ≤ e*(g*2^n+e)
  have h := Nat.le_add_right (g*2^n) e
  exact ⟨Nat.mul_pos hg (Nat.two_pow_pos n),he,Nat.mul_le_mul_left _ h,
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))) h)⟩

/-- The same Gibbs counts from the preparation are used in all four readouts.
This asserts the two-level worked example, not the general real theorem. -/
theorem preparation_cascade (ref prep : Bool → Nat) (full : ∀ i, 0<ref i)
    (interior : ∀ i, 0<prep i) :
    let a := hotOdds ref prep
    let b := coldOdds ref prep
    let g := gibbs ref a b
    (∀ q, NormalizedOpt levels ref (MeanFibre prep) q ↔ sameLaw levels q prep) ∧
    MeanFibre prep g ∧
    (∀ a' b', 0<a' → (MeanFibre prep (gibbs ref a' b') ↔ b*a' = a*b')) ∧
    (∀ (s : Bool → Nat) (i j : Bool),
      g i * gibbs s a b j = (ref i*s j) *
        (a^((if i then 0 else 1)+(if j then 0 else 1)) *
         b^((if i then 1 else 0)+(if j then 1 else 0)))) ∧
    (∀ K k, RowTotal levels levels K k →
      ((∀ q, output levels q K true = k*q true) ↔ K false true=0 ∧ K true false=0)) ∧
    (∀ K k, RowTotal levels levels K k → 0<k →
      ((∀ q, (cost levels (output levels q K) g).below ((cost levels q g).power k)) ↔
        ∀ i, output levels g K i=k*g i)) ∧
    (∀ n,
      let cooled := chart (g false*2^n) (g true)
      0<g false*2^n ∧ 0<cooled true ∧
      cooled true*(g false*2^n) ≤ g true*sumMass levels cooled ∧
      cooled true*(g false*n) ≤ g true*sumMass levels cooled) := by
  dsimp only
  have hp : 0<sumMass levels prep :=
    (total prep).symm ▸ Nat.lt_of_lt_of_le (interior false) (Nat.le_add_right ..)
  have ga : 0<hotOdds ref prep := Nat.mul_pos (full true) (interior false)
  have gb : 0<coldOdds ref prep := Nat.mul_pos (full false) (interior true)
  have gf : ∀ i, 0<gibbs ref (hotOdds ref prep) (coldOdds ref prep) i := by
    intro i
    cases i
    · exact Nat.mul_pos (full false) ga
    · exact Nat.mul_pos (full true) gb
  exact ⟨fun q => exact_equilibrium ref prep q full hp,
    gibbs_from_report ref prep (full false) (full true) (interior false) (interior true),
    inverse_temperature_unique ref prep (full false),
    fun s i j => product_equilibrium ref s _ _ i j,
    isolated_iff,
    fun K k h hk => free_energy_iff _ K k h hk gf,
    fun n => cooling _ _ (gf false) (gf true) n⟩

#print axioms mean_determines_law
#print axioms exact_equilibrium
#print axioms gibbs_from_report
#print axioms inverse_temperature_unique
#print axioms product_equilibrium
#print axioms energy_balance
#print axioms isolated_iff
#print axioms free_energy_decreases
#print axioms free_energy_iff
#print axioms cooling
#print axioms preparation_cascade
end NativeThermodynamics
