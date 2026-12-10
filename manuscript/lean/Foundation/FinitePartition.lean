import Mathlib

open MeasureTheory
open scoped BigOperators
set_option autoImplicit false

namespace IntelligentEpistemology.FinitePartition

theorem ambient_reading_to_finite_atoms {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure Ω) (cell : Ω → A) (hc : Measurable cell) (s : Finset A) :
    μ (cell ⁻¹' (↑s : Set A)) = ∑ a ∈ s, μ (cell ⁻¹' ({a} : Set A)) := by
  have he : cell ⁻¹' (↑s : Set A) = ⋃ a ∈ s, cell ⁻¹' ({a} : Set A) := by
    ext x
    simp
  rw [he]
  apply measure_biUnion_finset
  · intro a _ b _ hab
    change Disjoint (cell ⁻¹' ({a} : Set A)) (cell ⁻¹' ({b} : Set A))

    rw [Set.disjoint_left]
    intro x ha hb
    change cell x = a at ha
    change cell x = b at hb
    exact hab (ha.symm.trans hb)
  · intro a _
    exact hc (MeasurableSet.singleton a)

theorem finite_atom_normalization {Ω A : Type*} [Fintype A]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cell : Ω → A) (hc : Measurable cell) :
    (∑ a, μ (cell ⁻¹' ({a} : Set A))) = 1 := by
  rw [← ambient_reading_to_finite_atoms μ cell hc (Finset.univ : Finset A)]
  simp

end IntelligentEpistemology.FinitePartition
