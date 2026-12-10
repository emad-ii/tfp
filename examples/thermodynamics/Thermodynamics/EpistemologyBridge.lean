import Foundation.InformationCharacterization
import Thermodynamics.Collapse

namespace Sphere.Thermodynamics

open scoped BigOperators

/-- The example specializes the public TFP data-processing theorem to its
positive Gibbs reference. No extra Markov or detailed-balance hypothesis. -/
theorem gibbs_free_energy_from_epistemology {ι : Type} [Fintype ι] [Nonempty ι]
    (K : ι → ι → ℝ) (p μ E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 ≤ p i) (pn : ∑ i,p i = 1) (hμ : ∀ i, 0 < μ i)
    (hK : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j,K i j = 1)
    (stationary : channel K (gibbs μ E β) = gibbs μ E β) :
    kl (channel K p) μ + β * mean (channel K p) E ≤ kl p μ + β * mean p E := by
  let π := gibbs μ E β
  have hπ : ∀ i, 0 < π i := gibbs_positive μ E β hμ
  have hD := Foundation.Information.kl_data_processing
    (q := p) (p := π) (k := K) ⟨hp,pn⟩
    ⟨fun i => (hπ i).le, gibbs_sum μ E β hμ⟩
    (fun i => ⟨hK i,row i⟩) (fun i _ => (hπ i).ne')
  change kl (channel K p) (channel K π) ≤ kl p π at hD
  rw [show channel K π = π from stationary] at hD
  have ht := channel_probability K p hK hp row pn
  have h₁ := exact_free_energy_gap p μ E β hp hμ pn
  have h₂ := exact_free_energy_gap (channel K p) μ E β ht.1 hμ ht.2
  change kl (channel K p) (gibbs μ E β) ≤ kl p (gibbs μ E β) at hD
  linarith

#print axioms gibbs_free_energy_from_epistemology
end Sphere.Thermodynamics
