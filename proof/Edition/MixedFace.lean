import Edition.FaceNames
import Edition.FaceDigits

set_option genInjectivity false
namespace Edition.MixedFace
open RealKLExtension InteriorKL Optimization
open MixedLift (alphabet first second reference)
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

/-- U is the positive support of the candidate. An arbitrary reference may
carry mass on V. Neither the total grid nor the candidate/reference grid
ratio is constrained. -/
structure Face (U V : List X) where
  q : LawName (U++V)
  p : LawName (U++V)
  zero : ∀ k i, i ∈ V → q.counts k i=0
  F : Nat
  fpos : 0<F
  qfloor : ∀ k i, i∈U → sumMass (U++V) (q.counts k) ≤ F*q.counts k i
  pfloor : ∀ k i, i∈U → sumMass (U++V) (p.counts k) ≤ F*p.counts k i

private theorem splitMem (U V : List X) {i : X} (hm : i∈U++V) : i∈U ∨ i∈V := by
  induction U with
  | nil => exact .inr hm
  | cons x xs ih =>
    cases hm with
    | head => exact .inl (.head _)
    | tail _ h => rcases ih h with a|b
                  · exact .inl (.tail _ a)
                  · exact .inr b

theorem supported {U V : List X} (z : Face U V) (k : Nat) :
    Supported (U++V) (z.q.counts k) (z.p.counts k) := by
  intro i hi pos
  rcases splitMem U V hi with live | dead
  · cases eqn : z.p.counts k i with
    | zero =>
      have h := z.pfloor k i live
      rw [eqn,Nat.mul_zero] at h
      exact False.elim (Nat.not_lt_of_ge h (z.p.positive k))
    | succ n => exact Nat.zero_lt_succ _
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq (z.zero k i dead)) pos)

def candidate₁ [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) :
    LawName (alphabet U) :=
  FaceNames.name apart (a:=1) (b:=2) (by decide) z.q _
    (fun k => FaceNames.first_lift _ (z.zero k))

def candidate₂ [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) :
    LawName (alphabet U) :=
  FaceNames.name apart (a:=2) (b:=1) (by decide) z.q _
    (fun k => FaceNames.second_lift _ (z.zero k))

def driver [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) :
    LawName (alphabet U) :=
  FaceNames.name apart (a:=1) (b:=2) (by decide) z.p _
    (fun k => FaceNames.reference_lift U V (z.p.counts k))

def interior₁ [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) :
    InteriorPair (alphabet U) :=
  ⟨candidate₁ apart z,driver apart z,3*z.F,Nat.mul_pos (by decide) z.fpos,
   fun k => FaceNames.floor (FaceNames.first_lift _ (z.zero k)) (by decide) (by decide) z.fpos (z.qfloor k),
   fun k => FaceNames.floor (FaceNames.reference_lift U V _) (by decide) (by decide) z.fpos (z.pfloor k)⟩

def interior₂ [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) :
    InteriorPair (alphabet U) :=
  ⟨candidate₂ apart z,driver apart z,3*z.F,Nat.mul_pos (by decide) z.fpos,
   fun k => FaceNames.floor (FaceNames.second_lift _ (z.zero k)) (by decide) (by decide) z.fpos (z.qfloor k),
   fun k => FaceNames.floor (FaceNames.reference_lift U V _) (by decide) (by decide) z.fpos (z.pfloor k)⟩

def actual {U V : List X} (z : Face U V) (k : Nat) : RationalKL.BitValue :=
  RationalKL.finiteValue (U++V) (z.q.counts k) (z.p.counts k) (z.q.positive k) (z.p.positive k)
    ((cost_finite_iff _ _ _ (z.q.positive k)).mpr (supported z k))

theorem stage_evaluate {U V : List X} (z : Face U V) (k : Nat) :
    RationalKL.evaluate (U++V) (z.q.counts k) (z.p.counts k) (z.q.positive k) (z.p.positive k) =
      some (actual z k) :=
  dite_eq_left ((cost_finite_iff _ _ _ (z.q.positive k)).mpr (supported z k))

theorem stage_enclosure [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U)
    (z : Face U V) (k : Nat) :
    let d := upperNum (actual z k) k
    let b := upperNum (stage (interior₁ apart z) k) k
    let c := upperNum (stage (interior₂ apart z) k) k
    let u := upperDen (actual z k) k
    b+d*3+2*u ≤ c*2+4 ∧ c*2 ≤ b+d*3+2*u+2 := by
  let q := z.q.counts k
  let p := z.p.counts k
  let N := sumMass (U++V) q
  have fs := MixedLift.code_positive U V q p (z.q.positive k) (z.p.positive k) (supported z k)
  have raw := FaceDigits.affine_digit_error (cost (U++V) q p)
    (cost (alphabet U) (first N q) (reference U V p))
    (cost (alphabet U) (second N q) (reference U V p)) N (2^k) _ _ _
    fs.1.2 fs.2.1.2 fs.2.2.2 (MixedLift.code_identity U V q p (z.zero k))
    (FaceDigits.actual _ _ _ (z.q.positive k) (z.p.positive k) fs.1.2 k)
    (FaceDigits.actual _ _ _ ((candidate₁ apart z).positive k) ((driver apart z).positive k) fs.2.1.2 k)
    (FaceDigits.actual _ _ _ ((candidate₂ apart z).positive k) ((driver apart z).positive k) fs.2.2.2 k)
  rw [mul_assoc 2 N] at raw
  exact raw

theorem den₁ [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) (k : Nat) :
    upperDen (stage (interior₁ apart z) k) k = 3*upperDen (actual z k) k := by
  change sumMass (alphabet U) (first (sumMass (U++V) (z.q.counts k)) (z.q.counts k)) * 2^k = 3*(sumMass (U++V) (z.q.counts k)*2^k)
  rw [MixedLift.firstMass U V _ (z.zero k),mul_assoc]

theorem den₂ [DecidableEq X] {U V : List X} (apart : ∀ i∈V, i∉U) (z : Face U V) (k : Nat) :
    upperDen (stage (interior₂ apart z) k) k = 3*upperDen (actual z k) k := by
  change sumMass (alphabet U) (second (sumMass (U++V) (z.q.counts k)) (z.q.counts k)) * 2^k = 3*(sumMass (U++V) (z.q.counts k)*2^k)
  rw [MixedLift.secondMass U V _ (z.zero k),mul_assoc]

end Edition.MixedFace

#print axioms Edition.MixedFace.supported
#print axioms Edition.MixedFace.interior₁
#print axioms Edition.MixedFace.interior₂
#print axioms Edition.MixedFace.stage_evaluate
#print axioms Edition.MixedFace.stage_enclosure
#print axioms Edition.MixedFace.den₁
#print axioms Edition.MixedFace.den₂
