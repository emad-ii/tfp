import Foundation.PosteriorSampling
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace Foundation.EmpiricalFrequencies

noncomputable section

/-- Frequency of an observed category after n observations. -/
def frequency {Ω A : Type*} [DecidableEq A] (X : ℕ → Ω → A) (a : A)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, (if X i ω = a then (1 : ℝ) else 0)) / n

/-- The exact finite-alphabet SLLN input of manuscript §17.2. Applied
coordinatewise to indicators, the existing bounded strong law gives
simultaneous empirical convergence on a single full-measure event. -/
theorem frequencies_ae {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [DecidableEq A] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ a, Tendsto (fun n ↦ frequency X a n ω) atTop
      (𝓝 (μ.real {ω | X 0 ω = a})) := by
  rw [ae_all_iff]
  intro a
  let f : A → ℝ := Set.indicator {a} (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton a)
  have hZ : ∀ᵐ ω ∂μ, |(f ∘ X 0) ω| ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    simp only [Function.comp_apply, f, indicator_apply, mem_singleton_iff]
    split <;> norm_num
  have hset : MeasurableSet {ω | X 0 ω = a} := hmeas (measurableSet_singleton a)
  have hfg : (f ∘ X 0) = Set.indicator {ω | X 0 ω = a} (fun _ ↦ (1 : ℝ)) := by
    funext ω
    rfl
  have hm : (∫ ω, f (X 0 ω) ∂μ) = μ.real {ω | X 0 ω = a} := by
    change (∫ ω, (f ∘ X 0) ω ∂μ) = _
    rw [hfg]
    exact integral_indicator_one hset
  have hh := Foundation.PosteriorSampling.bounded_strong_law
    (fun i ↦ f ∘ X i) 1 (hf.comp hmeas) hZ
    (fun _ _ h ↦ (hind h).comp hf hf) (fun i ↦ (hid i).comp hf)
  have hfval (x : A) : f x = (if x = a then (1:ℝ) else 0) := by
    simp only [f, indicator_apply, mem_singleton_iff]
  rw [show (∫ ω, (f ∘ X 0) ω ∂μ) = μ.real {ω | X 0 ω = a} from hm] at hh
  simpa only [frequency, Function.comp_apply, hfval] using hh

#print axioms frequencies_ae
end
end Foundation.EmpiricalFrequencies
