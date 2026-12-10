import Thermodynamics.MUCompletion
import Thermodynamics.EpistemologyBridge
import Thermodynamics.MeanSelection
import Thermodynamics.ConverseTests

/-! The finite thermal example from the pinned MU accounting theorem.
A probability law, a multiplier, Gibbs preservation and all four law readouts
are conclusions. The theorem quantifies over descriptions of finite systems;
it does not choose physical observations or a channel. -/
open Filter
open scoped Topology BigOperators
namespace Sphere.Thermodynamics
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem gibbs_at_zero (μ E : ι → ℝ) (nμ : ∑ i, μ i = 1) :
    gibbs μ E 0 = μ := by
  funext i
  simp [gibbs, partition, nμ]

theorem reversible_entropy_tangent (μ E dp : ι → ℝ) (β : ℝ)
    (hμ : ∀ i, 0 < μ i) (zeroSum : ∑ i, dp i = 0) :
    -(∑ i, dp i * (Real.log (gibbs μ E β i / μ i) + 1)) =
      β * ∑ i, dp i * E i := by
  have atom (i : ι) : Real.log (gibbs μ E β i / μ i) =
      -β * E i - Real.log (partition μ E β) := by
    rw [Real.log_div (gibbs_positive μ E β hμ i).ne' (hμ i).ne', gibbs,
      Real.log_div (mul_ne_zero (hμ i).ne' (Real.exp_ne_zero _))
        (partition_positive μ E β hμ).ne',
      Real.log_mul (hμ i).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  simp_rw [atom]
  have h :
      (∑ i, dp i * (-β * E i - Real.log (partition μ E β) + 1)) =
        (-β) * (∑ i, dp i * E i) +
          (∑ i, dp i) * (1 - Real.log (partition μ E β)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, zeroSum]
  ring

/-- Readouts of the very same determined state, rather than independent
hypotheses or four unrelated existential statements. -/
structure ThermalReadouts (μ E π : ι → ℝ) (β : ℝ) : Prop where
  zeroth :
    ∀ {κ : Type} [Fintype κ] (ν F : κ → ℝ) (i : ι) (j : κ),
      gibbs (fun x : ι × κ => μ x.1 * ν x.2) (fun x => E x.1 + F x.2) β (i,j) =
        π i * gibbs ν F β j
  first :
    ∀ (P L : ℝ → ι → ℝ) (dp dE : ι → ℝ) (t : ℝ),
      P t = π → L t = E →
      (∀ i, HasDerivAt (fun x => P x i) (dp i) t) →
      (∀ i, HasDerivAt (fun x => L x i) (dE i) t) →
      HasDerivAt (fun x => ∑ i, P x i * L x i)
        ((∑ i, dp i * E i) + ∑ i, π i * dE i) t
  first_reversible :
    ∀ dp : ι → ℝ, (∑ i, dp i = 0) →
      -(∑ i, dp i * (Real.log (π i / μ i) + 1)) = β * ∑ i, dp i * E i
  second :
    ∀ K : ι → ι → ℝ, (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
      ((∀ p : ι → ℝ, Foundation.Information.IsLaw p →
        kl (channel K p) μ + β * mean (channel K p) E ≤ kl p μ + β * mean p E)
        ↔ channel K π = π)
  third_limit :
    ∀ m : ℝ, (∀ i, m ≤ E i) → (∃ i, E i = m) →
      Tendsto (gibbs μ E) atTop (𝓝 (GroundLimit.groundLaw μ E m))
  third_support :
    ∀ K : ι → ι → ℝ, (∀ i j, 0 ≤ K i j) →
      ((∀ p : ι → ℝ, (∀ i, 0 < p i) → (∑ i, p i = 1) →
        ∀ j, 0 < channel K p j) ↔ ∀ j, ∃ i, 0 < K i j)

theorem canonical_readouts (μ E : ι → ℝ) (β : ℝ) (hμ : ∀ i, 0 < μ i) :
    ThermalReadouts μ E (gibbs μ E β) β := by
  constructor
  · intro κ _ ν F i j
    exact product_gibbs μ E ν F β i j
  · intro P L dp dE t hp hE hP hL
    exact energy_balance _ E dp dE t P L hp hE hP hL
  · intro dp hz
    exact reversible_entropy_tangent μ E dp β hμ hz
  · intro K hK hrow
    constructor
    · intro h
      exact (free_energy_monotone_iff_gibbs_stationary K μ E β hK hμ hrow).mp
        (fun p hp pn => h p ⟨hp,pn⟩)
    · intro h p hp
      exact gibbs_free_energy_from_epistemology K p μ E β hp.1 hp.2 hμ hK hrow h
  · intro m low hit
    exact GroundLimit.gibbs_ground_limit hμ low hit
  · intro K hK
    exact keeps_support_iff K hK

/-- One conditional determination with no equilibrium or multiplier input.
The hypotheses are the upstream accounting interface and the finite question's
permitted reference and energy data. There is no Gibbs premise, no assumed
entropy maximizer, and no stationarity assumption. -/
theorem mu_entails_finite_thermodynamics
    (A : Foundation.Information.Accounting) (μ E : ι → ℝ) (U : ℝ)
    (hμ : ∀ i, 0 < μ i) (nμ : ∑ i, μ i = 1)
    (below : ∃ i, E i < U) (above : U < mean μ E) :
    ∃! ans : ℝ × (ι → ℝ),
      (0 < ans.1 ∧ mean (gibbs μ E ans.1) E = U) ∧
      (Foundation.Information.IsLaw ans.2 ∧ mean ans.2 E = U) ∧
      (∀ p, Foundation.Information.IsLaw p → mean p E = U →
        A.cost ans.2 μ ≤ A.cost p μ) ∧
      ans.2 = gibbs μ E ans.1 ∧ ThermalReadouts μ E ans.2 ans.1 := by
  classical
  let s := Finset.univ.image E
  have hs : s.Nonempty := Finset.univ_nonempty.image E
  let m := s.min' hs
  have hm : ∀ i, m ≤ E i := fun i => Finset.min'_le s _ (Finset.mem_image_of_mem E (Finset.mem_univ i))
  have hhit : ∃ i, E i = m := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := below
  have hv : ∃ i j, E i ≠ E j := by
    by_contra! flat
    have hf : mean μ E = E i := by
      unfold mean
      simp_rw [flat _ i, ← Finset.sum_mul, nμ, one_mul]
    linarith
  obtain ⟨β,hβ,hunique⟩ := existsUnique_positive_beta hμ hm hhit hv ((hm i).trans_lt hi)
    (by rwa [gibbs_at_zero μ E nμ])
  let π := gibbs μ E β
  have hπ : Foundation.Information.IsLaw π :=
    ⟨fun j => (gibbs_positive μ E β hμ j).le, gibbs_sum μ E β hμ⟩
  refine ⟨(β,π), ⟨hβ, ⟨hπ,hβ.2⟩, ?_, rfl, canonical_readouts μ E β hμ⟩, ?_⟩
  · intro p hp hpE
    by_cases he : p = π
    · rw [he]
    · exact (mu_accounting_determines_energy_completion A μ E β hμ nμ p hp
        (hpE.trans hβ.2.symm) he).le
  · intro ans hans
    have hb : ans.1 = β := hunique _ hans.1
    apply Prod.ext hb
    change ans.2 = π
    by_contra hne
    have strict := mu_accounting_determines_energy_completion A μ E β hμ nμ ans.2 hans.2.1.1
      (hans.2.1.2.trans hβ.2.symm) hne
    exact (not_lt_of_ge (hans.2.2.1 π hπ hβ.2)) strict

#print axioms reversible_entropy_tangent
#print axioms canonical_readouts
#print axioms mu_entails_finite_thermodynamics
end
end Sphere.Thermodynamics
