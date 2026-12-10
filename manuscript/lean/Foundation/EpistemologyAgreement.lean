import Mathlib

open scoped BigOperators

namespace Foundation.EpistemologyAgreement

private theorem sum_over_cells {Ω C : Type*} [Fintype Ω] [Fintype C]
    [DecidableEq C] (cell : Ω → C) (f : Ω → ℝ) :
    (∑ c, ∑ ω, if cell ω = c then f ω else 0) = ∑ ω, f ω := by
  rw [Finset.sum_comm]
  simp

/-- All positively weighted cells can share a posterior only if it is
the posterior on their union. Zero cells satisfy the cleared equation. -/
theorem common_region_posterior {Ω C : Type*} [Fintype Ω] [Fintype C]
    [DecidableEq C] (cell : Ω → C) (p h : Ω → ℝ) (a : ℝ)
    (ha : ∀ c, (∑ ω, if cell ω = c then h ω else 0) =
      a * ∑ ω, if cell ω = c then p ω else 0) :
    (∑ ω, h ω) = a * ∑ ω, p ω := by
  calc
    _ = ∑ c, ∑ ω, if cell ω = c then h ω else 0 := (sum_over_cells cell h).symm
    _ = ∑ c, a * ∑ ω, if cell ω = c then p ω else 0 :=
      Finset.sum_congr rfl (fun c _ => ha c)
    _ = _ := by rw [← Finset.mul_sum, sum_over_cells cell p]

/-- Finite Aumann arithmetic on a positive common-knowledge component.
The common-knowledge premise is encoded by partitioning that component for each agent;
p is the common prior mass and h its restriction to the target event. -/
theorem finite_common_region_agreement {Ω C D : Type*}
    [Fintype Ω] [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    (cells₁ : Ω → C) (cells₂ : Ω → D) (p h : Ω → ℝ) (a b : ℝ)
    (mass : (∑ ω, p ω) ≠ 0)
    (ha : ∀ c, (∑ ω, if cells₁ ω = c then h ω else 0) =
      a * ∑ ω, if cells₁ ω = c then p ω else 0)
    (hb : ∀ c, (∑ ω, if cells₂ ω = c then h ω else 0) =
      b * ∑ ω, if cells₂ ω = c then p ω else 0) : a = b := by
  have e := (common_region_posterior cells₁ p h a ha).symm.trans
    (common_region_posterior cells₂ p h b hb)
  exact (mul_eq_mul_right_iff.mp e).resolve_right mass

#print axioms common_region_posterior
#print axioms finite_common_region_agreement

end Foundation.EpistemologyAgreement
