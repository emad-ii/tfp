import Edition.ProjectedPosterior
set_option genInjectivity false
namespace Edition.MeasuredJointLaw
open Optimization
open FiniteBayes (Law Kernel)
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X]

/-- Finite coordinates of a displayed joint partition. Zeros may occur inside
either list. These are enumeration facts only. -/
structure Layout (X : Type u) (Y : Type v) where
  xs : List X
  ys : List Y
  xOnce : xs.Nodup
  yOnce : ys.Nodup
  xAll : ∀ i, i∈xs
  yAll : ∀ j, j∈ys
  nonempty : 0<ys.length

variable (A : Layout X Y) (table : X × Y → Nat)

abbrev cells := RationalChain.grid A.xs A.ys
abbrev margin := RationalChain.marginal A.ys table
abbrev raw := RationalChain.rawRow A.ys table
abbrev scale := RationalChain.denominator A.xs (fun i => sumMass A.ys (raw A table i))

theorem total_eq {I : Type _} (xs : List I) (p : I → Nat) : FiniteBayes.total xs p=sumMass xs p := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (p i + ·) ih

def prior (positive : 0<sumMass (cells A) table) : Law X Nat where
  support := A.xs
  distinct := A.xOnce
  mass := margin A table
  offSupport := fun i => Or.inl (A.xAll i)
  scale := sumMass (cells A) table
  positive := positive
  normalized := (total_eq _ _).trans (RationalChain.total_from_marginal _ _ _).symm

/-- A normalized conditional-row representative derived by disintegrating the
observed table. At zero marginal the representative is immaterial. -/
def channel : Kernel X Y Nat where
  support := A.ys
  distinct := A.yOnce
  weight := RationalChain.commonRows A.xs A.ys (raw A table)
  offSupport := fun _ b => Or.inl (A.yAll b)
  scale := scale A table
  positive := (RationalChain.disintegrate A.xs A.ys table A.nonempty).1
  normalized := fun i => (total_eq _ _).trans
    ((RationalChain.disintegrate A.xs A.ys table A.nonempty).2.1 i (A.xAll i))

abbrev reconstructed (positive : 0<sumMass (cells A) table) :=
  RationalChain.joint (prior A table positive).mass (channel A table).weight

theorem joint_recovers (positive : 0<sumMass (cells A) table) (ij : X × Y) :
    reconstructed A table positive ij=scale A table*table ij :=
  (RationalChain.disintegrate A.xs A.ys table A.nonempty).2.2 ij.1 (A.xAll _) ij.2 (A.yAll _)

private theorem sum_ext {I : Type _} (L : List I) (a b : I → Nat) (h : ∀ i, a i=b i) :
    sumMass L a=sumMass L b := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change a i+sumMass xs a=b i+sumMass xs b
    rw [h,ih]

theorem joint_same (positive : 0<sumMass (cells A) table) :
    sameLaw (cells A) table (reconstructed A table positive) := by
  let D := scale A table
  let L := cells A
  let t := reconstructed A table positive
  have total : sumMass L t=D*sumMass L table :=
    (sum_ext L t (fun i => D*table i) (joint_recovers A table positive)).trans (mass_rescale L table D)
  have dp : 0<D := (channel A table).positive
  refine ⟨positive,total ▸ Nat.mul_pos dp positive,?_⟩
  intro i _
  change sumMass L t*table i=sumMass L table*t i
  have e : t i = D*table i := joint_recovers A table positive i
  rw [total,e,← Arithmetic.mul_assoc,Nat.mul_comm (sumMass L table) D]

/-- The reconstructed joint assigns each signal its measured frequency in the
original table, with both normalizations shown by cross multiplication. -/
theorem calibrated_signal [DecidableEq Y] (positive : 0<sumMass (cells A) table) (b : Y) :
    RealKLExtension.eventMass (cells A) (ProjectedPosterior.signal b) table *
        (FiniteBayes.push (prior A table positive) (channel A table)).scale =
    sumMass (cells A) table * (FiniteBayes.push (prior A table positive) (channel A table)).mass b := by
  let p := prior A table positive
  let k := channel A table
  let E : X × Y → Bool := ProjectedPosterior.signal b
  let L := cells A
  let D := scale A table
  have eq := ProjectedPosterior.event_marginal p k b
  have sc : RealKLExtension.eventMass L E (reconstructed A table positive) =
      D * RealKLExtension.eventMass L E table := by
    change sumMass L _=D*sumMass L _
    apply (sum_ext L _ (fun i => D*(if E i then table i else 0)) ?_).trans (mass_rescale L _ D)
    intro i
    change (if E i then reconstructed A table positive i else 0)=_
    cases h : E i with
    | true => exact joint_recovers A table positive i
    | false => exact (Nat.mul_zero _).symm
  have e : (FiniteBayes.push p k).mass b=D*RealKLExtension.eventMass L E table := eq.symm.trans sc
  change _*(sumMass L table*D)=sumMass L table*(FiniteBayes.push p k).mass b
  rw [e,← Arithmetic.mul_assoc,← Arithmetic.mul_assoc,Nat.mul_comm (RealKLExtension.eventMass L E table) (sumMass L table),Arithmetic.mul_assoc,Nat.mul_comm (RealKLExtension.eventMass L E table) D,← Arithmetic.mul_assoc]

end Edition.MeasuredJointLaw
#print axioms Edition.MeasuredJointLaw.joint_recovers
#print axioms Edition.MeasuredJointLaw.joint_same
#print axioms Edition.MeasuredJointLaw.calibrated_signal
