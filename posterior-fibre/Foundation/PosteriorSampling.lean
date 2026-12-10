import Mathlib.Probability.StrongLaw

open scoped ProbabilityTheory
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace Foundation.PosteriorSampling

/-- Manuscript Lemma 17.1. The pinned strong law needs only pairwise
independence; a.e. boundedness gives integrability on a probability space. -/
theorem bounded_strong_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (M : ℝ)
    (hmeas : Measurable (Z 0)) (hbound : ∀ᵐ ω ∂μ, |Z 0 ω| ≤ M)
    (hind : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω) / n)
      atTop (𝓝 (∫ ω, Z 0 ω ∂μ)) := by
  have hint : Integrable (Z 0) μ :=
    (integrable_const M).mono' hmeas.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using hbound)
  exact strong_law_ae_real Z hint hind hid

#print axioms bounded_strong_law
end Foundation.PosteriorSampling
