import Foundation.ProjectionGeometry
import Mathlib

/-! # Constraints and noncompact references (§§11.7, 12.4)
Linear output constraints restrict the simplex. Changes of units preserve a
reference *class*, not a probability on an unbounded coordinate. -/

namespace Foundation.ConstraintAndReference
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- A lower bound is an upper bound on the negative; an equality is their
intersection. Coordinate, support, and moment bounds are consequently all
closed halfspaces. Arbitrarily many constraints may be intersected. -/
theorem feasible_closed_convex {ι J : Type*} [Fintype ι]
    (F : J → (ι → ℝ) →L[ℝ] ℝ) (u : J → ℝ) :
    let C := {q : ι → ℝ | Foundation.Information.IsLaw q ∧ ∀ j, F j q ≤ u j}
    IsClosed C ∧ Convex ℝ C := by
  let laws := Foundation.Information.momentFamily (J := Empty) (fun j => nomatch j)
    (fun j => nomatch j) (ι := ι)
  have hlaw (q : ι → ℝ) : q ∈ laws ↔ Foundation.Information.IsLaw q := by
    simp [laws, Foundation.Information.momentFamily]
  have hC : {q : ι → ℝ | Foundation.Information.IsLaw q ∧ ∀ j, F j q ≤ u j} =
      laws ∩ ⋂ j, {q | F j q ≤ u j} := by ext q; simp [hlaw]
  dsimp only
  rw [hC]
  exact ⟨(Foundation.Information.isClosed_momentFamily _ _).inter
      (isClosed_iInter fun j => isClosed_le (F j).continuous continuous_const),
    (Foundation.Information.convex_momentFamily _ _).inter
      (convex_iInter fun j => convex_halfSpace_le (F j).isLinear (u j))⟩

/-- No finite nonzero translation-invariant probability exists on the real
line. Haar uniqueness supplies proportionality to volume; evaluating the
whole line rules out both scalar alternatives. -/
theorem no_translation_probability (ν : Measure ℝ) [ν.IsAddLeftInvariant] :
    ¬ IsProbabilityMeasure ν := by
  intro hin
  let := hin
  let k := ν.addHaarScalarFactor volume
  have hh : ν = k • volume := isAddLeftInvariant_eq_smul ν volume
  have hu := congrArg (fun (m : Measure ℝ) => m univ) hh
  change ν univ = (k • (volume : Measure ℝ)) univ at hu
  rw [measure_univ, Measure.smul_apply, Real.volume_univ] at hu
  by_cases hk : k = 0
  · simp [hk] at hu
  · simp [ENNReal.smul_def, hk] at hu

def expCoordinate : ℝ ≃ᵐ Ioi (0:ℝ) := Real.expOrderIso.toHomeomorph.toMeasurableEquiv

/-- All positive rescalings, written in their additive log coordinate. -/
def dilate (t : ℝ) (y : Ioi (0:ℝ)) : Ioi (0:ℝ) := expCoordinate (t + expCoordinate.symm y)

theorem dilate_val (t : ℝ) (y : Ioi (0:ℝ)) :
    (dilate t y).val = Real.exp t * y.val := by
  change Real.exp (t + Real.expOrderIso.symm y) = _
  rw [← Real.log_of_pos y.property]
  rw [Real.exp_add, Real.exp_log y.property]

theorem logarithm_translates (ν : Measure (Ioi (0:ℝ)))
    (hs : ∀ t, ν.map (dilate t) = ν) : (ν.map expCoordinate.symm).IsAddLeftInvariant := by
  constructor
  intro t
  have hm : Measurable (dilate t) :=
    expCoordinate.measurable.comp (measurable_const.add expCoordinate.symm.measurable)
  have he : (fun z : ℝ => t + z) ∘ expCoordinate.symm =
      expCoordinate.symm ∘ dilate t := by funext y; simp [dilate]
  have ht : Measurable (fun z : ℝ => t + z) := measurable_const.add measurable_id
  rw [map_map ht expCoordinate.symm.measurable, he,
    ← map_map expCoordinate.symm.measurable hm, hs t]

theorem no_scale_probability (ν : Measure (Ioi (0:ℝ))) (hs : ∀ t, ν.map (dilate t) = ν) :
    ¬ IsProbabilityMeasure ν := by
  intro hin
  let := hin
  let := logarithm_translates ν hs
  exact no_translation_probability (ν.map expCoordinate.symm)
    ((Measure.isProbabilityMeasure_map_iff expCoordinate.symm.measurable.aemeasurable).2 hin)

/-- The invariant reference on positive scales is the image of Lebesgue
measure by exp. The same pushforward takes every locally finite invariant
reference to its scalar multiple. -/
theorem scale_haar (ν : Measure (Ioi (0:ℝ))) (hs : ∀ t, ν.map (dilate t) = ν)
    [IsFiniteMeasureOnCompacts (ν.map expCoordinate.symm)] :
    ∃ k : ℝ≥0, ν = k • (volume : Measure ℝ).map expCoordinate := by
  let := logarithm_translates ν hs
  have he := isAddLeftInvariant_eq_smul (ν.map expCoordinate.symm) volume
  refine ⟨(ν.map expCoordinate.symm).addHaarScalarFactor volume, ?_⟩
  have he' := congrArg (fun (m : Measure ℝ) => m.map expCoordinate) he
  simpa only [expCoordinate.map_map_symm, Measure.map_smul _ expCoordinate.measurable.aemeasurable] using he'

theorem scale_reference_invariant (t : ℝ) :
    ((volume : Measure ℝ).map expCoordinate).map (dilate t) = volume.map expCoordinate := by
  have hm : Measurable (dilate t) :=
    expCoordinate.measurable.comp (measurable_const.add expCoordinate.symm.measurable)
  have he : dilate t ∘ expCoordinate = expCoordinate ∘ (fun z : ℝ => t + z) := by
    funext z; simp [dilate]
  have ht : Measurable (fun z : ℝ => t + z) := measurable_const.add measurable_id
  rw [map_map hm expCoordinate.measurable, he,
    ← map_map expCoordinate.measurable ht,
    IsAddLeftInvariant.map_add_left_eq_self]

#print axioms feasible_closed_convex
#print axioms no_translation_probability
#print axioms no_scale_probability
#print axioms scale_haar
#print axioms scale_reference_invariant
end
end Foundation.ConstraintAndReference
