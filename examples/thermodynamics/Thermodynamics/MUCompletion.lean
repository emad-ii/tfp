import Foundation.InformationCharacterization
import Thermodynamics.FiniteGibbs

open scoped BigOperators
namespace Sphere.Thermodynamics

/-- Transport the public finite MU accounting classification to the energy fibre.
The positive accounting scale cannot change the unique completion. -/
theorem mu_accounting_determines_energy_completion {ι : Type} [Fintype ι] [Nonempty ι]
    (A : Foundation.Information.Accounting) (μ E : ι → ℝ) (β : ℝ)
    (hμ : ∀ i, 0 < μ i) (nμ : ∑ i, μ i = 1)
    (p : ι → ℝ) (hp : Foundation.Information.IsLaw p)
    (hE : mean p E = mean (gibbs μ E β) E) (hne : p ≠ gibbs μ E β) :
    A.cost (gibbs μ E β) μ < A.cost p μ := by
  obtain ⟨c,hc,hform⟩ := Foundation.Information.accounting_determines_kl A
  have hμlaw : Foundation.Information.IsLaw μ := ⟨fun i => (hμ i).le,nμ⟩
  have hg : Foundation.Information.IsLaw (gibbs μ E β) :=
    ⟨fun i => (gibbs_positive μ E β hμ i).le, gibbs_sum μ E β hμ⟩
  rw [hform hg hμlaw (fun i _ => (hμ i).ne'),
      hform hp hμlaw (fun i _ => (hμ i).ne')]
  exact mul_lt_mul_of_pos_left (fixed_mean_unique p μ E β hp.1 hμ hp.2 hE hne) hc

/-- In the counting-symmetric case the Gibbs completion is the Shannon
MaxEnt answer, using the public theorem equating the full optimizer sets. -/
theorem counting_thermo_maxent {ι : Type} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (p : ι → ℝ)
    (hp : Foundation.Information.IsLaw p)
    (hE : mean p E = mean (gibbs (Foundation.Information.uniform ι) E β) E) :
    Foundation.Information.entropy p ≤
      Foundation.Information.entropy (gibbs (Foundation.Information.uniform ι) E β) := by
  let μ := Foundation.Information.uniform ι
  have hμ : ∀ i, 0 < μ i := by
    intro i
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  let C : Set (ι → ℝ) := {q | Foundation.Information.IsLaw q ∧ mean q E = mean (gibbs μ E β) E}
  have hg : gibbs μ E β ∈ C :=
    ⟨⟨fun i => (gibbs_positive μ E β hμ i).le, gibbs_sum μ E β hμ⟩, rfl⟩
  have hk : ∀ q ∈ C, Foundation.Information.kl (gibbs μ E β) μ ≤ Foundation.Information.kl q μ := by
    intro q hq
    by_cases he : q = gibbs μ E β
    · rw [he]
    · exact (fixed_mean_unique q μ E β hq.1.1 hμ hq.1.2 hq.2 he).le
  exact (Foundation.Information.counting_min_iff_max C (fun _ hq => hq.1) hg).mp hk p ⟨hp,hE⟩

#print axioms mu_accounting_determines_energy_completion
#print axioms counting_thermo_maxent
end Sphere.Thermodynamics
