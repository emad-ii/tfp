import Edition.HardEvidenceProjection
import Edition.FiniteBayes
set_option genInjectivity false

namespace Edition.ProjectedPosterior
open Optimization RealKLExtension HardEvidenceProjection
open FiniteBayes (Law Kernel push posterior)
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq Y]

def signal (b : Y) (p : X × Y) : Bool := decide (p.2 = b)

private theorem absent (ys : List Y) (w : Y → Nat) (b : Y) (out : b ∉ ys) :
    sumMass ys (fun j => if j = b then w j else 0) = 0 := by
  induction ys with
  | nil => rfl
  | cons j t ih =>
    have jb : j ≠ b := fun eq => out (eq ▸ List.Mem.head _)
    change (if j=b then w j else 0) + _ = 0
    rw [ite_eq_right jb,ih (fun h => out (.tail _ h)),Nat.zero_add]

private theorem selected (ys : List Y) (w : Y → Nat) (b : Y) (once : ys.Nodup) (inside : b ∈ ys) :
    sumMass ys (fun j => if j = b then w j else 0) = w b := by
  induction ys with
  | nil => cases inside
  | cons j t ih =>
    cases once with | cons distinct rest =>
    have fresh : j ∉ t := fun h => distinct j h rfl
    change (if j=b then w j else 0) + _ = w b
    by_cases eq : j=b
    · subst j
      rw [ite_eq_left rfl,absent t w b fresh,Nat.add_zero]
    · cases inside with
      | head => exact False.elim (eq rfl)
      | tail _ mem => rw [ite_eq_right eq,Nat.zero_add,ih rest mem]

private theorem sum_to_total (xs : List X) (f g : X → Nat) (same : ∀ x, f x = g x) :
    sumMass xs f = FiniteBayes.total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (congrArg (· + sumMass xs f) (same a)).trans (congrArg (g a + ·) ih)

private theorem splitMem (b : Y) (ys : List Y) : b ∈ ys ∨ b ∉ ys := by
  induction ys with
  | nil => exact Or.inr (fun h => nomatch h)
  | cons j t ih =>
    rcases (inferInstance : Decidable (b=j)) with no | yes
    · rcases ih with inside | out
      · exact Or.inl (.tail _ inside)
      · exact Or.inr (fun h => by cases h with | head => exact no rfl | tail _ mem => exact out mem)
    · exact Or.inl (yes ▸ List.Mem.head _)

/-- The event normalizer in the KL projection is the actual pushed marginal
of this prior and channel, even if the recorded output has probability zero. -/
theorem event_marginal (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) :
    eventMass (RationalChain.grid p.support k.support) (signal b) (RationalChain.joint p.mass k.weight) =
      (push p k).mass b := by
  let f := restrict (signal b) (RationalChain.joint p.mass k.weight)
  change sumMass (RationalChain.grid p.support k.support) f = _
  rw [RationalChain.total_from_marginal]
  apply sum_to_total
  intro i
  change sumMass k.support (fun j => if decide (j=b) then p.mass i*k.weight i j else 0) = _
  have form (ys : List Y) : sumMass ys (fun j => if decide (j=b) then p.mass i*k.weight i j else 0) =
      sumMass ys (fun j => if j=b then p.mass i*k.weight i j else 0) := by
    induction ys with
    | nil => rfl
    | cons j t ih =>
      change (if decide (j=b) then _ else 0) + _ = (if j=b then _ else 0) + _
      rw [ih]
      by_cases eq : j=b
      · subst j
        rw [decide_eq_true (rfl : b=b),ite_eq_left (rfl : b=b)]
        rfl
      · rw [decide_eq_false eq,ite_eq_right eq];rfl
  exact Eq.trans (form k.support) (by
    rcases splitMem b k.support with h | h
    · exact selected k.support _ b k.distinct h
    · rw [absent _ _ b h,(k.offSupport i b).resolve_left h,Nat.mul_zero])

/-- Every optimal joint count table has the actual reached Bayes weights
on the observed signal slice and zero elsewhere. Conversely those weights,
with any positive overall presentation, are exactly the complete KL report. -/
theorem optimizer_iff_posterior (p : Law X Nat) (k : Kernel X Y Nat) (b : Y)
    (positive : 0 < (push p k).mass b) (q : X × Y → Nat) :
    let L := RationalChain.grid p.support k.support
    NormalizedOpt L (RationalChain.joint p.mass k.weight) (Face L (signal b)) q ↔
      0 < sumMass L q ∧ ∀ ij, ij ∈ L →
        (posterior p k b positive).scale * q ij =
          sumMass L q * (if signal b ij then (posterior p k b positive).mass ij.1 else 0) := by
  let L := RationalChain.grid p.support k.support
  let joint := RationalChain.joint p.mass k.weight
  have norm := event_marginal p k b
  have good : 0 < eventMass L (signal b) joint := norm.symm ▸ positive
  apply (optimizer_iff L (signal b) joint q good).trans
  have cell (ij : X × Y) : restrict (signal b) joint ij =
      (if signal b ij then (posterior p k b positive).mass ij.1 else 0) := by
    rcases ij with ⟨a,j⟩
    by_cases eq : j=b
    · subst j;rfl
    · change (if decide (j=b) then _ else 0) = (if decide (j=b) then _ else 0)
      rw [decide_eq_false eq]
      rfl
  have scale : sumMass L (restrict (signal b) joint) = (posterior p k b positive).scale := norm
  constructor
  · intro h
    exact ⟨h.1,fun ij mem => (scale ▸ cell ij ▸ h.2.2 ij mem)⟩
  · rintro ⟨total,eq⟩
    exact ⟨total,good,fun ij mem => (scale.symm ▸ (cell ij).symm ▸ eq ij mem)⟩

/-- Existence of a finite-cost joint optimizer is exactly positive probability
of the signal in the original channel. This also identifies the null case. -/
theorem reached_iff_attained (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) :
    let L := RationalChain.grid p.support k.support
    (∃ q, NormalizedOpt L (RationalChain.joint p.mass k.weight) (Face L (signal b)) q) ↔
      0 < (push p k).mass b := by
  exact (attainment_iff _ _ _).trans ⟨fun h => event_marginal p k b ▸ h,
                                       fun h => (event_marginal p k b).symm ▸ h⟩

#print axioms absent
#print axioms selected
#print axioms sum_to_total
end Edition.ProjectedPosterior
#print axioms Edition.ProjectedPosterior.reached_iff_attained
#print axioms Edition.ProjectedPosterior.event_marginal
#print axioms Edition.ProjectedPosterior.optimizer_iff_posterior
