import Thermodynamics.SecondLaw
namespace Sphere.Thermodynamics
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped BigOperators

theorem channel_probability (K : ι → ι → ℝ) (p : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hp : ∀ i, 0 ≤ p i)
    (rows : ∀ i, ∑ j, K i j = 1) (pn : ∑ i, p i = 1) :
    (∀ j, 0 ≤ channel K p j) ∧ ∑ j, channel K p j = 1 := by
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hK i j))
  · unfold channel
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, rows, mul_one, pn]

theorem kl_contraction_iff_stationary (K : ι → ι → ℝ) (q : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hq : ∀ i, 0 < q i)
    (rows : ∀ i, ∑ j, K i j = 1) (qn : ∑ i, q i = 1) :
    (∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
        kl (channel K p) q ≤ kl p q) ↔ channel K q = q := by
  constructor
  · intro contract
    by_contra hne
    have h := channel_probability K q hK (fun i => (hq i).le) rows qn
    have pos := kl_positive (channel K q) q h.1 hq h.2 qn hne
    have nonpos := contract q (fun i => (hq i).le) qn
    have zero : kl q q = 0 := by
      unfold kl
      exact Finset.sum_eq_zero fun i _ => by simp [(hq i).ne']
    rw [zero] at nonpos
    exact (not_lt_of_ge nonpos) pos
  · intro stationary p hp pn
    exact stationary_kl_contracts K p q hK hp hq rows (congrFun stationary)

theorem free_energy_monotone_iff_gibbs_stationary [Nonempty ι]
    (K : ι → ι → ℝ) (μ E : ι → ℝ) (β : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hμ : ∀ i, 0 < μ i)
    (rows : ∀ i, ∑ j, K i j = 1) :
    (∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      kl (channel K p) μ + β * mean (channel K p) E ≤ kl p μ + β * mean p E) ↔
        channel K (gibbs μ E β) = gibbs μ E β := by
  rw [← kl_contraction_iff_stationary K (gibbs μ E β) hK
    (gibbs_positive μ E β hμ) rows (gibbs_sum μ E β hμ)]
  constructor <;> intro h p hp pn
  all_goals
    have chan := channel_probability K p hK hp rows pn
    have h₁ := exact_free_energy_gap p μ E β hp hμ pn
    have h₂ := exact_free_energy_gap (channel K p) μ E β chan.1 hμ chan.2
    have hv := h p hp pn
    linarith

#print axioms channel_probability
#print axioms kl_contraction_iff_stationary
#print axioms free_energy_monotone_iff_gibbs_stationary
end
end Sphere.Thermodynamics
