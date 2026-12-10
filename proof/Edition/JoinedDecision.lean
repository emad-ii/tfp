import Edition.Decision
import Edition.Cascade
import Edition.FiniteBayes
import Edition.RationalGibbs
import Edition.CredalReportCapstone

namespace Edition.JoinedDecision
open Edition.FiniteBayes Edition.Decision Edition.Channel
universe u v w
variable {X : Type u} {S : Type v} {A : Type w}

-- The two expectations read the same finite law and channel used by §16.1.
def priorNum (p : Law X Nat) (u : X → Nat) : Nat :=
  total p.support (fun x => p.mass x * u x)

def cellNum (p : Law X Nat) (k : Kernel X S Nat) (u : X → Nat) (s : S) : Nat :=
  total p.support (fun x => jointNumerator p k s x * u x)

theorem totalCongr {Y : Type u} (xs : List Y) (f g : Y → Nat) (eq : ∀ y, f y = g y) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change f y + total ys f = g y + total ys g
    rw [eq y, ih]

theorem stochasticTower (p : Law X Nat) (k : Kernel X S Nat) (u : X → Nat) :
    total k.support (cellNum p k u) = priorNum p u * k.scale := by
  exact (totalCongr k.support _ _ (fun s =>
    totalCongr p.support _ _ (fun x => by
      change (p.mass x * k.weight x s) * u x = (p.mass x * u x) * k.weight x s
      rw [Edition.Arithmetic.mul_assoc, Edition.Arithmetic.mul_assoc, Nat.mul_comm (k.weight x s)]))).trans
      (total_marginal p.support (fun x => p.mass x * u x) k)

theorem posteriorPayoff (p : Law X Nat) (k : Kernel X S Nat) (u : X → Nat) (s : S)
    (h : 0 < (push p k).mass s) :
    priorNum (posterior p k s h) u = cellNum p k u s ∧
    ((Optimization.Ratio.mk ((push p k).mass s) (p.scale * k.scale)).times
      ⟨priorNum (posterior p k s h) u, (posterior p k s h).scale⟩).equalValue
      ⟨cellNum p k u s, p.scale * k.scale⟩ := by
  refine ⟨rfl, ?_⟩
  exact (signalContribution _ _ _ (push p k).positive h).2.2

theorem sumMassTotal {Y : Type u} (xs : List Y) (f : Y → Nat) :
    Optimization.sumMass xs f = total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + Optimization.sumMass xs f = f x + total xs f
    rw [ih]

theorem nullPayoff (p : Law X Nat) (k : Kernel X S Nat) (u : A → X → Nat)
    (a : A) (as : List A) (s : S) (zero : (push p k).mass s = 0) :
    (∀ b, cellNum p k (u b) s = 0) ∧
    menuValue natMaxOrder (fun b => cellNum p k (u b) s) a as = 0 := by
  let weights := jointNumerator p k s
  have hm : Optimization.sumMass p.support weights = 0 := (sumMassTotal _ _).trans zero
  have score (b : A) : Optimization.weightedSum p.support weights (u b) = cellNum p k (u b) s :=
    sumMassTotal _ _
  have h := nullCell p.support weights hm u a as
  refine ⟨fun b => (score b).symm.trans (h.1 b), ?_⟩
  have same : ∀ (tail : List A), menuValue natMaxOrder (fun b => cellNum p k (u b) s) a tail =
      menuValue natMaxOrder (fun b => Optimization.weightedSum p.support weights (u b)) a tail := by
    intro tail
    induction tail with
    | nil => exact (score a).symm
    | cons b bs ih =>
      change natMaxOrder.join (cellNum p k (u b) s) _ =
        natMaxOrder.join (Optimization.weightedSum p.support weights (u b)) _
      rw [ih, score b]
  exact (same as).trans h.2

theorem menuScale (pay : A → Nat) (c : Nat) (a : A) (as : List A) :
    menuValue natMaxOrder (fun b => pay b * c) a as = menuValue natMaxOrder pay a as * c := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    change natMaxOrder.join (pay b * c) (menuValue natMaxOrder (fun d => pay d * c) a bs) =
      natMaxOrder.join (pay b) (menuValue natMaxOrder pay a bs) * c
    rw [ih]
    unfold natMaxOrder
    dsimp only
    split <;> split
    · rfl
    · rename_i h hn
      exact Nat.le_antisymm
        (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_ge hn))) h
    · rename_i hn h
      exact (hn (Nat.mul_le_mul_right _ h)).elim
    · rfl

theorem noLossFromSignal (p : Law X Nat) (k : Kernel X S Nat) (utility : A → X → Nat)
    (a : A) (as : List A) :
    let before : Optimization.Ratio := ⟨menuValue natMaxOrder (fun b => priorNum p (utility b)) a as * k.scale, p.scale * k.scale⟩
    let after : Optimization.Ratio := ⟨total k.support (fun s =>
      menuValue natMaxOrder (fun b => cellNum p k (utility b) s) a as), p.scale * k.scale⟩
    before.finite ∧ after.finite ∧ before.below after := by
  have compared := signalValue natMaxOrder (cellIntegral k.support)
    (fun u => priorNum p u * k.scale) utility
    (fun b => cellNum p k (utility b)) a as
    (fun b _ => (sumMassTotal _ _).trans (stochasticTower _ _ _))
  have hn := compared.2 _ (sumMassTotal _ _)
  rw [menuScale] at hn
  exact ⟨(push p k).positive, (push p k).positive, Nat.mul_le_mul_right _ hn⟩

open Edition.CredalDetermination

-- Both actions are compared under the SAME law, hence with the same
-- strictly positive denominator. No global common scale is needed.
theorem weakComparison (p : Law X Nat) (u v : X → Nat) :
    (Optimization.Ratio.mk (priorNum p u) p.scale).below
      ⟨priorNum p v, p.scale⟩ ↔ priorNum p u ≤ priorNum p v := by
  change priorNum p u * p.scale ≤ priorNum p v * p.scale ↔ _
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h p.positive, Nat.mul_le_mul_right p.scale⟩

theorem strictComparison (p : Law X Nat) (u v : X → Nat) :
    priorNum p u * p.scale < priorNum p v * p.scale ↔ priorNum p u < priorNum p v :=
  ⟨fun h => Nat.lt_of_not_ge (fun g => Nat.not_le_of_gt h (Nat.mul_le_mul_right p.scale g)),
    fun h => Nat.mul_lt_mul_of_pos_right h p.positive⟩

-- In the finite-sum specialization the report theorem's score table is
-- computed from the retained laws and the specified utility.
theorem credalFromLaw (allow : Law X Nat → Prop) (u : A → X → Nat) (a : A) (as : List A) :
    let d := dominates allow (fun b p => priorNum p (u b)) Nat.le Nat.lt
    let R := report d (a :: as)
    (∀ b, R b ↔ b ∈ a :: as ∧ ∀ c, c ∈ a :: as → ¬ d c b) ∧ DN (∃ b, R b) := by
  have h := Edition.CredalReportCapstone.exactReport allow (fun b p => priorNum p (u b))
    Nat.le Nat.lt Nat.lt_irrefl Nat.le_trans Nat.lt_of_lt_of_le a as
  exact ⟨h.1, h.2.2.2.1⟩

-- The credal permission predicate is the actual upstream normalized path.
-- It is not replaced by a hand-picked posterior or tie-break.
theorem reportAfterRevision (B : Edition.Cascade.EventReadout X) (xs : List X)
    (initial retained fresh : (X → Nat) → Prop)
    (valid : ∀ x, initial x → 0 < Optimization.sumMass xs x) (atoms : 0 < xs.length)
    (u : A → X → Nat) (a : A) (as : List A) :
    let permission := fun p : Law X Nat => p.support = xs ∧
      Optimization.NormalizedPath xs (Optimization.cost xs)
        (fun _ : Unit => True) (fun _ _ => 1)
        initial retained fresh () B.atom p.mass
    let d := dominates permission (fun b p => priorNum p (u b)) Nat.le Nat.lt
    (∀ p : Law X Nat, permission p ↔ p.support = xs ∧
      Optimization.NormalizedMax xs initial B.atom ∧
      Optimization.NormalizedOpt xs B.atom (fun x => retained x ∧ fresh x) p.mass) ∧
    DN (∃ b, report d (a :: as) b) := by
  dsimp only
  exact ⟨fun p => ⟨fun h => ⟨h.1,(Edition.Cascade.counting_then_revision B xs initial retained fresh p.mass valid atoms).mp h.2⟩,
      fun h => ⟨h.1,(Edition.Cascade.counting_then_revision B xs initial retained fresh p.mass valid atoms).mpr h.2⟩⟩,
    (credalFromLaw _ u a as).2⟩

open Edition.Optimization

/-- Integer valuation in units of tau log(radix), on compact finite support.
These are the exact exponential weights, not rounded real weights. -/
def tilt (p levels : X → Nat) (radix : Nat) (x : X) : Nat :=
  p x * radix ^ levels x

theorem tiltSupport (p levels : X → Nat) (radix : Nat) (base : 0 < radix) (x : X) :
    0 < tilt p levels radix x ↔ 0 < p x := by
  refine ⟨fun h => Nat.pos_of_ne_zero (fun z => ?_), fun h => Nat.mul_pos h (Nat.pow_pos base)⟩
  change 0 < p x * radix ^ levels x at h
  rw [z, Nat.zero_mul] at h
  exact Nat.not_lt_zero _ h

private theorem powLevels (r n k : Nat) : (r^k)^n = r^(n*k) := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.pow_zero, Nat.pow_zero]
  | succ n ih => rw [Nat.pow_succ, ih, Nat.succ_mul, power_add]

theorem tiltProduct (xs : List X) (q p levels : X → Nat) (radix : Nat) :
    weightProduct xs q (tilt p levels radix) =
      weightProduct xs q p * radix ^ weightedSum xs q levels := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change (p x * radix ^ levels x) ^ q x * weightProduct tail q (tilt p levels radix) =
      (p x ^ q x * weightProduct tail q p) * radix ^ (q x * levels x + weightedSum tail q levels)
    rw [ih, product_power, power_add, powLevels, shuffle]

theorem tiltFactor (xs : List X) (q p levels : X → Nat) (radix : Nat) :
    referenceFactor xs q p (tilt p levels radix) =
      ⟨(sumMass xs (tilt p levels radix)) ^ (sumMass xs q) * weightProduct xs q p,
        (sumMass xs p) ^ (sumMass xs q) * (weightProduct xs q p * radix ^ weightedSum xs q levels)⟩ := by
  dsimp only [referenceFactor]
  rw [tiltProduct]

theorem tiltMassPositive (xs : List X) (p levels : X → Nat) (radix : Nat) (base : 0 < radix)
    (hp : 0 < sumMass xs p) : 0 < sumMass xs (tilt p levels radix) := by
  suffices h : sumMass xs p ≤ sumMass xs (tilt p levels radix) from Nat.lt_of_lt_of_le hp h
  clear hp
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x tail ih =>
    change p x + sumMass tail p ≤ p x * radix ^ levels x + sumMass tail (tilt p levels radix)
    have one : 1 ≤ radix ^ levels x := Nat.succ_le_of_lt (Nat.pow_pos base)
    have below := Nat.mul_le_mul_left (p x) one
    rw [Nat.mul_one] at below
    exact Nat.add_le_add below ih

theorem tiltOptimality (xs : List X) (q p levels : X → Nat) (radix : Nat) (base : 0 < radix)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p)
    (supp : Supported xs q p) :
    let t := tilt p levels radix
    let e := cost xs q t
    e.finite ∧ e.equalValue ((cost xs q p).times (referenceFactor xs q p t)) ∧
    e.denominator ≤ e.numerator ∧
    (e.denominator = e.numerator ↔
      ∀ i, i ∈ xs → q i * sumMass xs t = t i * sumMass xs q) := by
  have ht := tiltMassPositive xs p levels radix base hp
  have comp := change_reference xs q p (tilt p levels radix) hq hp supp
    (fun i hi qi => (tiltSupport p levels radix base i).mpr (supp i hi qi))
  exact ⟨comp.2.1, comp.2.2.2, Edition.RationalGibbs.cost_nonneg _ _ _ hq ht,
    Edition.RationalGibbs.cost_eq_one_iff _ _ _ hq ht⟩

end Edition.JoinedDecision
#print axioms Edition.JoinedDecision.stochasticTower
#print axioms Edition.JoinedDecision.posteriorPayoff
#print axioms Edition.JoinedDecision.noLossFromSignal
#print axioms Edition.JoinedDecision.totalCongr
#print axioms Edition.JoinedDecision.sumMassTotal
#print axioms Edition.JoinedDecision.menuScale
#print axioms Edition.JoinedDecision.weakComparison
#print axioms Edition.JoinedDecision.strictComparison
#print axioms Edition.JoinedDecision.credalFromLaw
#print axioms Edition.JoinedDecision.nullPayoff
#print axioms Edition.JoinedDecision.reportAfterRevision
#print axioms Edition.JoinedDecision.tiltSupport
#print axioms Edition.JoinedDecision.tiltProduct
#print axioms Edition.JoinedDecision.tiltFactor
#print axioms Edition.JoinedDecision.tiltOptimality
#print axioms Edition.JoinedDecision.tiltMassPositive
