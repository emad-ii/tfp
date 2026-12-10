import Thermodynamics.GroundLimit
import Thermodynamics.ThermalSlope

open Filter
open scoped Topology BigOperators
namespace Sphere.Thermodynamics
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem cold_mean {μ E : ι → ℝ} {m : ℝ}
    (hμ : ∀ i, 0 < μ i) (lower : ∀ i, m ≤ E i) (hit : ∃ i, E i = m) :
    Tendsto (fun β => mean (gibbs μ E β) E) atTop (𝓝 m) := by
  classical
  have hg := tendsto_pi_nhds.mp (GroundLimit.gibbs_ground_limit hμ lower hit)
  have hh := tendsto_finsetSum Finset.univ (fun i _ => (hg i).mul_const (E i))
  have hz : 0 < GroundLimit.groundMass μ E m := by
    obtain ⟨j,hj⟩ := hit
    apply Finset.sum_pos'
    · intro i _
      simp [GroundLimit.groundWeight, ite_nonneg, (hμ i).le]
    · exact ⟨j, Finset.mem_univ _, by simpa [GroundLimit.groundWeight,hj] using hμ j⟩
  have hx : ∑ i, GroundLimit.groundLaw μ E m i * E i = m := by
    calc
      _ = ∑ i, (GroundLimit.groundWeight μ E m i * m) /
          GroundLimit.groundMass μ E m := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : E i = m
        · simp [GroundLimit.groundLaw, hi, div_mul_eq_mul_div]
        · simp [GroundLimit.groundLaw, GroundLimit.groundWeight, hi]
      _ = m := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
        change GroundLimit.groundMass μ E m * m / GroundLimit.groundMass μ E m = m
        field_simp
  rw [hx] at hh
  exact hh

/-- No inverse temperature is supplied: it is uniquely recovered from a
mean strictly between the cold endpoint and the infinite-temperature mean. -/
theorem existsUnique_positive_beta {μ E : ι → ℝ} {m U : ℝ}
    (hμ : ∀ i, 0 < μ i) (lower : ∀ i, m ≤ E i) (hit : ∃ i, E i = m)
    (varies : ∃ i j, E i ≠ E j)
    (hu : m < U) (hh : U < mean (gibbs μ E 0) E) :
    ∃! β : ℝ, 0 < β ∧ mean (gibbs μ E β) E = U := by
  let f := fun β => mean (gibbs μ E β) E
  have ha : StrictAnti f := mean_strictAnti μ E hμ varies
  have hcont : Continuous f := continuous_iff_continuousAt.mpr
      (fun β => (hasDeriv_energy μ E β hμ).continuousAt)
  have hbelow : ∀ᶠ b in (atTop : Filter ℝ), f b < U :=
    (cold_mean hμ lower hit).eventually (eventually_lt_nhds hu)
  obtain ⟨b,hb,hbu⟩ := (hbelow.and (eventually_ge_atTop (0 : ℝ))).exists
  have hx : U ∈ Set.Icc (f b) (f 0) := ⟨hb.le,hh.le⟩
  obtain ⟨β,hβ,he⟩ := intermediate_value_Icc' hbu hcont.continuousOn hx
  have hpos : 0 < β := lt_of_le_of_ne hβ.1 (by
    intro hzero
    rw [← hzero] at he
    exact (ne_of_gt hh) he)
  refine ⟨β, ⟨hpos,he⟩, fun β' hβ' => ?_⟩
  exact ha.injective (hβ'.2.trans he.symm)

#print axioms cold_mean
#print axioms existsUnique_positive_beta
end
end Sphere.Thermodynamics
