import Edition.LogReal
import Edition.LogSeparation
import Edition.RationalGibbs

namespace Edition.RationalKL
open Edition.Optimization Edition.PointScore
universe u
variable {X : Type u}

/-- The numerator stream is enclosed at width 2^(-k); divide both endpoints
by the indicated strictly positive total. Thus the KL unit is one bit. -/
structure BitValue where
  divisor : Nat
  divisor_pos : 0 < divisor
  stream : LogReal.BinaryBracket

/-- Gibbs puts the reciprocal of the exponentiated code in (0,1]. -/
def reciprocal (xs : List X) (q p : X → Nat) (hq : 0 < sumMass xs q)
    (hp : 0 < sumMass xs p) (finite : (cost xs q p).finite) : Mass :=
  ⟨(cost xs q p).denominator, (cost xs q p).numerator, finite,
    RationalGibbs.cost_nonneg xs q p hq hp⟩

def finiteValue (xs : List X) (q p : X → Nat) (hq : 0 < sumMass xs q)
    (hp : 0 < sumMass xs p) (finite : (cost xs q p).finite) : BitValue :=
  ⟨sumMass xs q,hq,LogReal.minusLogTwo (reciprocal xs q p hq hp finite)⟩

/-- None denotes the support failure, with the extended KL convention +∞. -/
def evaluate (xs : List X) (q p : X → Nat) (hq : 0 < sumMass xs q)
    (hp : 0 < sumMass xs p) : Option BitValue :=
  if h : 0 < (cost xs q p).denominator then some (finiteValue xs q p hq hp h) else none

theorem finite_iff_support (xs : List X) (q p : X → Nat) (hq : 0 < sumMass xs q)
    (hp : 0 < sumMass xs p) :
    (∃ v, evaluate xs q p hq hp = some v) ↔ Supported xs q p := by
  constructor
  · intro ⟨v,hv⟩
    apply (cost_finite_iff xs q p hq).mp
    unfold evaluate at hv
    split at hv
    next he => exact he
    next => cases hv
  · intro hs
    have hf := (cost_finite_iff xs q p hq).mpr hs
    exact ⟨finiteValue xs q p hq hp hf, dite_eq_left hf⟩

theorem infinite_iff_support_failure (xs : List X) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) :
    evaluate xs q p hq hp = none ↔ ¬ Supported xs q p := by
  constructor
  · intro e hs
    obtain ⟨_,hv⟩ := (finite_iff_support xs q p hq hp).mpr hs
    have contra := hv.symm.trans e
    cases contra
  · intro hn
    exact dite_eq_right (fun h => hn ((cost_finite_iff xs q p hq).mp h))

/-- Exact rational endpoint certificates at every precision. At index k the
interval for KL has denominator (sumMass xs q)*2^k. -/
theorem bracket_certificate (xs : List X) (q p : X → Nat) (hq : 0 < sumMass xs q)
    (hp : 0 < sumMass xs p) (h : (cost xs q p).finite) (k : Nat) :
    let code := cost xs q p
    let t := 2^k
    let digit := (finiteValue xs q p hq hp h).stream.numerator k
    code.numerator^t ≤ code.denominator^t * 2^digit ∧
      ∀ j, digit = j+1 → code.denominator^t * 2^j < code.numerator^t :=
  LogBracket.upper_spec (reciprocal xs q p hq hp h) (2^k)

theorem same_law_zero_stream (xs : List X) (q p : X → Nat) (hq : 0 < sumMass xs q)
    (hp : 0 < sumMass xs p) (h : (cost xs q p).finite)
    (same : ∀ i, i ∈ xs → q i * sumMass xs p = p i * sumMass xs q)
    (k : Nat) : (finiteValue xs q p hq hp h).stream.numerator k = 0 := by
  apply Nat.le_zero.mp
  apply LogReal.upper_minimal
  change (cost xs q p).numerator ^ (2^k) ≤ (cost xs q p).denominator ^ (2^k) * 2^0
  rw [Nat.pow_zero,Nat.mul_one, (RationalGibbs.cost_eq_one_iff xs q p hq hp).mpr same]
  exact Nat.le_refl _

/-- Some computed bracket has a strictly positive lower endpoint. -/
def SeparatedFromZero (b : BitValue) : Prop := ∃ k, 1 < b.stream.numerator k

theorem positive_iff_different_laws (xs : List X) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite) :
    SeparatedFromZero (finiteValue xs q p hq hp hf) ↔
      ¬ ∀ i, i ∈ xs → q i * sumMass xs p = p i * sumMass xs q := by
  constructor
  · rintro ⟨k, hk⟩ same
    rw [same_law_zero_stream xs q p hq hp hf same k] at hk
    exact Nat.not_lt_zero _ hk
  · intro different
    have ne := fun he => different ((RationalGibbs.cost_eq_one_iff xs q p hq hp).mp he)
    have lt := (Nat.lt_or_eq_of_le (RationalGibbs.cost_nonneg xs q p hq hp)).resolve_right ne
    refine ⟨(cost xs q p).denominator, LogReal.index_lt_upper _ _ 1 ?_⟩
    exact LogSeparation.strict_power_gap hf lt

theorem zero_iff_same_law (xs : List X) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite) :
    (¬ SeparatedFromZero (finiteValue xs q p hq hp hf)) ↔
      ∀ i, i ∈ xs → q i * sumMass xs p = p i * sumMass xs q := by
  constructor
  · intro notPositive
    cases Nat.decEq (cost xs q p).denominator (cost xs q p).numerator with
    | isTrue h => exact (RationalGibbs.cost_eq_one_iff xs q p hq hp).mp h
    | isFalse h =>
      exact (notPositive ((positive_iff_different_laws xs q p hq hp hf).mpr
        (fun same => h ((RationalGibbs.cost_eq_one_iff xs q p hq hp).mpr same)))).elim
  · intro same hp'
    exact ((positive_iff_different_laws xs q p hq hp hf).mp hp') same

end Edition.RationalKL
#print axioms Edition.RationalKL.evaluate
#print axioms Edition.RationalKL.finite_iff_support
#print axioms Edition.RationalKL.infinite_iff_support_failure
#print axioms Edition.RationalKL.bracket_certificate
#print axioms Edition.RationalKL.same_law_zero_stream

#print axioms Edition.RationalKL.positive_iff_different_laws
#print axioms Edition.RationalKL.zero_iff_same_law
