import Thermodynamics.MeanOrigin
import Thermodynamics.ExchangeCollapse

open scoped BigOperators unitInterval
open Foundation.Information Foundation.Probability Foundation.ProbabilityExtensions

namespace Sphere.Thermodynamics
noncomputable section

/-- The retained datum is the preparation, not a supplied numeric mean.
The class-preserving equation is the equality of reports; its mean
form is derived from the point readings and weighted aggregation. -/
theorem thermal_determination_from_preparation {Ω K : Type}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {G : RefinementGrid unitInterval} {J : PartialJoin G}
    (B : ProductReadout J (Finset Ω) K) (reference prepared : K)
    (A : Accounting) (R : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (support : ∀ i, 0 < Foundation.QuantitativeCascade.atoms B reference i)
    (below : ∃ i, R (Pi.single i 1) < R (Foundation.QuantitativeCascade.atoms B prepared))
    (above : R (Foundation.QuantitativeCascade.atoms B prepared) <
      R (Foundation.QuantitativeCascade.atoms B reference)) :
    let μ := Foundation.QuantitativeCascade.atoms B reference
    let q := Foundation.QuantitativeCascade.atoms B prepared
    let E : Ω → ℝ := fun i => R (Pi.single i 1)
    (∀ p, R p = R q ↔ mean p E = mean q E) ∧
    ∃! ans : ℝ × (Ω → ℝ),
      (0 < ans.1 ∧ R (gibbs μ E ans.1) = R q) ∧
      (IsLaw ans.2 ∧ R ans.2 = R q) ∧
      (∀ p, IsLaw p → R p = R q → A.cost ans.2 μ ≤ A.cost p μ) ∧
      ans.2 = gibbs μ E ans.1 ∧ ThermalReadouts μ E ans.2 ans.1 := by
  let E : Ω → ℝ := fun i => R (Pi.single i 1)
  have h (p : Ω → ℝ) : R p = mean p E := linear_report_eq_mean R E (fun _ => rfl) p
  have hb : ∃ i, E i < mean (Foundation.QuantitativeCascade.atoms B prepared) E := by
    rw [← h]
    exact below
  have ha : mean (Foundation.QuantitativeCascade.atoms B prepared) E <
      mean (Foundation.QuantitativeCascade.atoms B reference) E := by
    rw [← h, ← h]
    exact above
  refine ⟨fun p => by rw [h p, h], ?_⟩
  let μ := Foundation.QuantitativeCascade.atoms B reference
  let q := Foundation.QuantitativeCascade.atoms B prepared
  change ∃! ans : ℝ × (Ω → ℝ),
      (0 < ans.1 ∧ R (gibbs μ E ans.1) = R q) ∧
      (IsLaw ans.2 ∧ R ans.2 = R q) ∧
      (∀ p, IsLaw p → R p = R q → A.cost ans.2 μ ≤ A.cost p μ) ∧
      ans.2 = gibbs μ E ans.1 ∧ ThermalReadouts μ E ans.2 ans.1
  simpa only [h] using mu_cascade_thermal_determination B reference A E
    (mean (Foundation.QuantitativeCascade.atoms B prepared) E) support hb ha

/-- A single marked exchange 0+2 ↔ 1+1 determines the additive level law
up to origin and unit. The displayed normalization is only a coordinate. -/
theorem normalized_exchange_energy (f : Fin 3 → ℝ)
    (h : f 0 + f 2 = 2 * f 1) (origin : f 0 = 0) (unit : f 1 = 1) :
    f = fun i => (i.val : ℝ) := by
  ext i
  obtain ⟨a,b,hf⟩ := (three_level_exchange_line f).mp h
  have h0 := hf 0
  have h1 := hf 1
  norm_num at h0 h1
  have ha : a = 0 := by linarith
  have hb : b = 1 := by linarith
  rw [hf, ha, hb, one_mul, zero_add]

#print axioms thermal_determination_from_preparation
#print axioms normalized_exchange_energy
end
end Sphere.Thermodynamics
