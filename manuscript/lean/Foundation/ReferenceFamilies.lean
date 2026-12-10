import Foundation.PosteriorConclusion
import Foundation.MethodExtensions
import Mathlib

/-! # Reference and learning
The question supplies its symmetry, metric, or affine structure; it may
supply several. The inference retains every eligible reference and
chooses only when equivalence identifies all eligible ones. -/

namespace Foundation.ReferenceFamilies
open MeasureTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

/-! ## §11.6. Which references survive? -/

open TopologicalSpace in
/-- The normalized invariant probability on a transitive compact action.
Haar establishes existence. Comparing two iterated integrals establishes
uniqueness without assuming Haar uniqueness on the acted-on space. -/
theorem compact_transitive {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [MulAction G X] (x₀ : X)
    (action : Measurable (fun gx : G × X => gx.1 • gx.2))
    (onto : ∀ x : X, ∃ g : G, g • x₀ = x) :
    ∃! ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ g : G, Measure.map (fun x => g • x) ν = ν := by
  let H := Measure.haarMeasure (⊤ : PositiveCompacts G)
  have hH : IsProbabilityMeasure H := ⟨by
    simpa only [PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))⟩
  let R : Measure G := H.inv
  have hR : IsProbabilityMeasure R := by
    change IsProbabilityMeasure (H.map (Inv.inv : G → G))
    exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 hH
  let orbit (x : X) : G → X := fun g => g • x
  have mob (x : X) : Measurable (orbit x) := action.comp (measurable_id.prodMk measurable_const)
  have ma (g : G) : Measurable (fun x : X => g • x) := action.comp (measurable_const.prodMk measurable_id)
  let ν := H.map (orbit x₀)
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (mob x₀).aemeasurable).2 hH
  have invariant (g : G) : Measure.map (fun x => g • x) ν = ν := by
    rw [Measure.map_map (ma g) (mob x₀), show (fun x : X => g • x) ∘ orbit x₀ =
      orbit x₀ ∘ (fun h : G => g*h) by funext h; exact (mul_smul g h x₀).symm,
      ← Measure.map_map (mob x₀) (measurable_const_mul g), map_mul_left_eq_self H g]
  have compare (η : Measure X) [IsProbabilityMeasure η]
      (invη : ∀ g : G, Measure.map (fun x => g • x) η = η) :
      η = R.map (orbit x₀) := by
    ext B hB
    let f (g : G) (x : X) : ℝ≥0∞ := B.indicator 1 (g • x)
    have mf : Measurable (Function.uncurry f) :=
      (measurable_const.indicator hB).comp action
    have eq₁ (g : G) : ∫⁻ x, f g x ∂η = η B := by
      change ∫⁻ x, B.indicator 1 ((fun x : X => g • x) x) ∂η = _
      rw [← lintegral_map (f := B.indicator (1 : X → ℝ≥0∞))
        (measurable_const.indicator hB) (ma g), invη,lintegral_indicator_one hB]
    have eq₂ (x : X) : (∫⁻ g, f g x ∂ R) = (R.map (orbit x₀)) B := by
      obtain ⟨h, rfl⟩ := onto x
      simp only [f, ← mul_smul]
      rw [lintegral_mul_right_eq_self (μ := R) (fun k => B.indicator 1 (orbit x₀ k)) h,
        ← lintegral_map (f := B.indicator (1 : X → ℝ≥0∞)) (measurable_const.indicator hB) (mob x₀), lintegral_indicator_one hB]
    simpa only [eq₁, eq₂, lintegral_const, measure_univ, mul_one] using
      lintegral_lintegral_swap (μ := R) (ν := η) mf.aemeasurable
  refine ⟨ν, ⟨hν,invariant⟩, fun η hη => ?_⟩
  have := hη.1
  exact (compare η hη.2).trans (compare ν invariant).symm

/-- Metric induced density: a congruent coordinate matrix obeys the
Jacobian rule for its volume element. The preserving transformations
are metric-preserving re-descriptions, not arbitrary affine changes
holding the old matrix entries fixed. -/
theorem fisher_density_change {I : Type*} [Fintype I] [DecidableEq I]
    (J g : Matrix I I ℝ) :
    Real.sqrt ((J.transpose * g * J).det) = |J.det| * Real.sqrt g.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show J.det * g.det * J.det = J.det^2 * g.det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Exact Jacobian transport of metric volume across an injective chart
change. The matrix congruence of the two metric readings comes from the
given pullback metric, not from inferential or probabilistic premises. -/
theorem fisher_volume_transport {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → (I → ℝ)) (f' : (I → ℝ) → (I → ℝ) →L[ℝ] (I → ℝ))
    (g : (I → ℝ) → Matrix I I ℝ) {s : Set (I → ℝ)} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (inj : Set.InjOn f s) :
    let J := fun x => LinearMap.toMatrix' ((f' x).toLinearMap)
    let vol := fun (G : Matrix I I ℝ) => ENNReal.ofReal (Real.sqrt G.det)
    (∫⁻ x in f '' s, vol (g x)) =
      ∫⁻ x in s, vol ((J x).transpose * g (f x) * J x) := by
  intro J vol
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd inj (fun x => vol (g x))]
  apply setLIntegral_congr_fun hs
  intro x _
  change ENNReal.ofReal |(f' x).det| * ENNReal.ofReal (Real.sqrt (g (f x)).det) = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [vol,fisher_density_change,J,LinearMap.det_toMatrix']

/-- Glue compatible volumes on a countable measurable chart cover.
Compatibility is only required on pairwise overlaps. It can be discharged
using the explicit Jacobian equality above. -/
theorem volume_glues {X : Type*} [MeasurableSpace X] (U : ℕ → Set X) (loc : ℕ → Measure X)
    (hu : ∀ i, MeasurableSet (U i)) (cover : ⋃ i, U i = Set.univ)
    (overlap : ∀ i j, (loc i).restrict (U i ∩ U j) = (loc j).restrict (U i ∩ U j)) :
    ∃! μ : Measure X, ∀ i, μ.restrict (U i) = (loc i).restrict (U i) := by
  let D := disjointed U
  let μ := Measure.sum fun j => (loc j).restrict (D j)
  have hm (j : ℕ) : MeasurableSet (D j) := MeasurableSet.disjointed hu j
  have huD : ⋃ j, D j = Set.univ := (iUnion_disjointed).trans cover
  have hglue (i : ℕ) : μ.restrict (U i) = (loc i).restrict (U i) := by
    rw [Measure.restrict_sum _ (hu i)]
    have eq (j : ℕ) : ((loc j).restrict (D j)).restrict (U i) =
        ((loc i).restrict (U i)).restrict (D j) := by
      have sub : U i ∩ D j ⊆ U i ∩ U j :=
        Set.inter_subset_inter_right _ (disjointed_subset U j)
      have h := congrArg (fun η : Measure X => η.restrict (U i ∩ D j)) (overlap i j).symm
      simp only [Measure.restrict_restrict_of_subset sub] at h
      rw [Measure.restrict_restrict (hu i),Measure.restrict_restrict (hm j),Set.inter_comm (D j)]
      exact h
    simp_rw [eq]
    rw [← Measure.restrict_iUnion (disjoint_disjointed U) hm, huD,Measure.restrict_univ]
  exact ⟨μ,hglue,fun ν hν => Measure.ext_of_iUnion_eq_univ cover
    (fun i => (hν i).trans (hglue i).symm)⟩

/-- A nonzero finite reference has exactly one rescaling to a probability.
Zero and infinite mass give explicit normalization obstructions. -/
theorem normalization {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (∃! c : ℝ≥0∞, IsProbabilityMeasure (c • μ)) ↔
      μ Set.univ ≠ 0 ∧ μ Set.univ ≠ ∞ := by
  simp only [isProbabilityMeasure_iff, Measure.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨c, hc, _⟩
    constructor
    · intro hz; rw [hz, mul_zero] at hc; exact zero_ne_one hc
    · intro ht
      rw [ht] at hc
      by_cases hz : c = 0
      · rw [hz, zero_mul] at hc
        exact zero_ne_one hc
      · rw [ENNReal.mul_top hz] at hc
        exact (by simp : (∞ : ℝ≥0∞) ≠ 1) hc
  · rintro ⟨hz,ht⟩
    refine ⟨(μ Set.univ)⁻¹, ENNReal.inv_mul_cancel hz ht, ?_⟩
    intro c hc
    calc
      c = c * (μ Set.univ * (μ Set.univ)⁻¹) := by rw [ENNReal.mul_inv_cancel hz ht,mul_one]
      _ = (μ Set.univ)⁻¹ := by rw [← mul_assoc,hc,one_mul]

/-- Equality of references survives a change of presentation. A
measure-preserving redescription transports the whole invariant set by
conjugacy; no preferred representative is chosen. -/
theorem invariant_redescription {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (acts : I → X → X) (mact : ∀ i, Measurable (acts i))
    (μ : Measure X) :
    (∀ i, Measure.map (acts i) μ = μ) ↔
      ∀ i, Measure.map (e ∘ acts i ∘ e.symm) (μ.map e) = μ.map e := by
  have action (i : I) : Measurable (e ∘ acts i ∘ e.symm) :=
    e.measurable.comp ((mact i).comp e.symm.measurable)
  have transport (i : I) :
      Measure.map (e ∘ acts i ∘ e.symm) (μ.map e) = (Measure.map (acts i) μ).map e := by
    rw [Measure.map_map (action i) e.measurable, Measure.map_map e.measurable (mact i)]
    congr 1
    funext x
    simp
  simp only [transport]
  exact ⟨fun h i => congrArg (Measure.map e) (h i),
    fun h i => e.measurableEmbedding.map_injective (h i)⟩

/-- Positive finite rescaling preserves and reflects invariance; the
class is a quotient by units of the nonnegative real scalars. -/
def referenceSetoid (X : Type*) [MeasurableSpace X] : Setoid (Measure X) where
  r μ ν := ∃ c : ℝ≥0ˣ, ν = (c : ℝ≥0) • μ
  iseqv := by
    constructor
    · intro μ
      exact ⟨1, by simp⟩
    · rintro μ ν ⟨c,rfl⟩
      exact ⟨c⁻¹, by rw [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]⟩
    · rintro μ ν ξ ⟨c,rfl⟩ ⟨d,rfl⟩
      exact ⟨d*c, by rw [smul_smul,Units.val_mul]⟩

/-- A supplied class of usable measures (for example, finite positive
mass, or usable sigma-finiteness) is tested against precisely the
transformations in the problem. Neither a group nor a reference is
inferred from a coordinate label. -/
def referenceFamily {X I : Type*} [MeasurableSpace X] (acts : I → X → X)
    (usable : Measure X → Prop) : Set (Quotient (referenceSetoid X)) :=
  (Quotient.mk (referenceSetoid X)) '' {μ | usable μ ∧ ∀ i, μ.map (acts i) = μ}

/-- The family gives a single class exactly when a usable invariant
reference exists and every other eligible measure is a rescaling of
that reference; emptiness corresponds to an obstruction to eligibility,
not to arbitrary choice of a substitute reference. -/
theorem reference_answer_cases {X I : Type*} [MeasurableSpace X] (acts : I → X → X)
    (usable : Measure X → Prop) :
    (referenceFamily acts usable = ∅ ↔
      ∀ μ : Measure X, ¬(usable μ ∧ ∀ i, μ.map (acts i) = μ)) ∧
    ((∃! a, a ∈ referenceFamily acts usable) ↔
      ∃ μ : Measure X, (usable μ ∧ ∀ i, μ.map (acts i) = μ) ∧
        ∀ ν : Measure X, (usable ν ∧ ∀ i, ν.map (acts i) = ν) →
          ∃ c : ℝ≥0ˣ, ν = (c : ℝ≥0) • μ) := by
  constructor
  · rw [referenceFamily,Set.image_eq_empty]
    exact ⟨fun he μ h => (Set.eq_empty_iff_forall_notMem.mp he) μ h,
      Set.eq_empty_iff_forall_notMem.mpr⟩
  · constructor
    · rintro ⟨a,⟨μ,hμ,rfl⟩,one⟩
      exact ⟨μ,hμ,fun ν hν => Quotient.exact (one _ ⟨ν,hν,rfl⟩).symm⟩
    · rintro ⟨μ,hμ,only⟩
      exact ⟨_,⟨μ,hμ,rfl⟩,by
        rintro a ⟨ν,hν,rfl⟩
        exact (Quotient.sound (only ν hν)).symm⟩

private theorem map_reference_compatible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {μ ν : Measure X} (h : (referenceSetoid X).r μ ν) :
    (referenceSetoid Y).r (μ.map e) (ν.map e) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c, hc ▸ Measure.map_smul c.val e.measurable.aemeasurable⟩

noncomputable def relabelReference {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) : Quotient (referenceSetoid X) ≃ Quotient (referenceSetoid Y) where
  toFun := Quotient.map (Measure.map e) (fun ⦃_ _⦄ h => map_reference_compatible e h)
  invFun := Quotient.map (Measure.map e.symm) (fun ⦃_ _⦄ h => map_reference_compatible e.symm h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn
    simp
  right_inv := by
    intro q
    induction q using Quotient.inductionOn
    simp

/-- Carry the entire allowed reference family to the new presentation,
including empty or plural results. Compatibility of local admissibility
with this redescription is checked separately from invariance. -/
theorem relabel_reference_family {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (acts : I → X → X) (mact : ∀ i, Measurable (acts i))
    (usable : Measure X → Prop) (usable' : Measure Y → Prop)
    (hu : ∀ μ, usable μ ↔ usable' (μ.map e)) :
    relabelReference e '' referenceFamily acts usable =
      referenceFamily (fun i => e ∘ acts i ∘ e.symm) usable' := by
  ext r
  constructor
  · rintro ⟨_,⟨μ,⟨hm,hi⟩,rfl⟩,rfl⟩
    exact ⟨μ.map e,⟨(hu μ).mp hm,(invariant_redescription e acts mact μ).mp hi⟩,rfl⟩
  · rintro ⟨ν,⟨hn,hi⟩,rfl⟩
    let μ := ν.map e.symm
    have eq : μ.map e = ν := by simp [μ]
    refine ⟨Quotient.mk _ μ,⟨μ,⟨(hu μ).mpr (by rwa [eq]),
      (invariant_redescription e acts mact μ).mpr (by rwa [eq])⟩,rfl⟩,?_⟩
    change Quotient.mk _ (μ.map e) = _
    rw [eq]

/-! ## §21.1. Simultaneous concentration, not one exceptional set per radius -/

open Foundation.Information Foundation.PosteriorConclusion Filter ProbabilityTheory

private theorem integrable_likelihood {Ω Q : Type*} {A : Type}
    [MeasurableSpace Q] [Fintype A] (π : Measure Q) [IsProbabilityMeasure π]
    (X : ℕ → Ω → A) (q : Q → A → ℝ)
    (laws : ∀ x, IsLaw (q x)) (hmeasq : ∀ a, Measurable fun x => q x a)
    (ω : Ω) (n : ℕ) : Integrable (likelihood q X ω n) π := by
  have cap (x : Q) (a : A) : q x a ≤ 1 :=
    (Finset.single_le_sum (f := q x) (fun j _ => (laws x).1 j)
      (Finset.mem_univ a)).trans_eq (laws x).2
  change Integrable (fun x => ∏ i ∈ Finset.range n, q x (X i ω)) π
  simpa using PosteriorPriorIntegration.integrable_finite_likelihood (π := π) X ω q
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun x => (laws x).1) cap hmeasq n

theorem posterior_mono_support {Ω Q : Type*} {A : Type} [MeasurableSpace Q] [Fintype A]
    (π : Measure Q) [IsProbabilityMeasure π]
    (X : ℕ → Ω → A) (q : Q → A → ℝ)
    (laws : ∀ x, IsLaw (q x)) (hmeasq : ∀ a, Measurable fun x => q x a)
    (ω : Ω) (n : ℕ) {F B : Set Q} (h : F ⊆ B) :
    posterior π q X ω n F ≤ posterior π q X ω n B := by
  have hi := integrable_likelihood π X q laws hmeasq ω n
  have hnon : 0 ≤ likelihood q X ω n := fun x => Finset.prod_nonneg fun i _ => (laws x).1 _
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_set hi.integrableOn (ae_of_all _ hnon) (ae_of_all _ h)) (integral_nonneg hnon)

theorem metric_le_two_tv {A : Type} [Fintype A] (p q : A → ℝ) :
    dist p q ≤ 2 * tv p q := by
  rw [tv, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  change ‖p - q‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)]
  intro a
  exact Finset.single_le_sum (f := fun j => |p j - q j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ a)

/-- On one probability-one event, the posterior probability of the
complement of every open neighbourhood of the true observational law
tends to zero. No uncountable intersection of probability-one events
is made: the countable balls of radii 1/(j+1) suffice. -/
theorem every_neighbourhood_ae {Ω Q : Type*} {A : Type}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (π : Measure Q) [IsProbabilityMeasure π]
    (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (q : Q → A → ℝ) (laws : ∀ x, IsLaw (q x)) (hmeasq : ∀ a, Measurable fun x => q x a)
    (hprior : ∀ r : ℝ, 0 < r → 0 < π.real (klBall (lawOf μ X) q r)) :
    ∀ᵐ ω ∂μ, (∀ᶠ n : ℕ in atTop, 0 < ∫ x, likelihood q X ω n x ∂π) ∧
      ∀ U : Set (A → ℝ), IsOpen U → lawOf μ X ∈ U →
        Tendsto (fun n => posterior π q X ω n {x | q x ∉ U}) atTop (𝓝 0) ∧
        Tendsto (fun n => posterior π q X ω n {x | q x ∈ U}) atTop (𝓝 1) := by
  let r (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
  have events (j : ℕ) := concentration_ae (π := π) X hmeas hind hid q laws hmeasq hprior
    (d := r j) (by dsimp [r]; positivity)
  filter_upwards [ae_all_iff.2 events] with ω hω
  refine ⟨(hω 0).1, ?_⟩
  intro U hU hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hU _ hp
  obtain ⟨j,hj⟩ := exists_nat_gt (2 / ε)
  have small : 2*r j < ε := by
    dsimp [r]
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    have hv := (div_lt_iff₀ hε).mp hj
    nlinarith
  have sub : {x | q x ∉ U} ⊆ {x | r j ≤ tv (lawOf μ X) (q x)} := by
    intro x hx
    change r j ≤ _
    by_contra! hs
    apply hx
    apply hball
    rw [Metric.mem_ball,dist_comm]
    exact (metric_le_two_tv _ _).trans_lt ((mul_lt_mul_of_pos_left hs (by norm_num)).trans small)
  have hz : Tendsto (fun n => posterior π q X ω n {x | q x ∉ U}) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hω j).2
    · exact Filter.Eventually.of_forall fun n => div_nonneg
        (integral_nonneg fun x => Finset.prod_nonneg fun i _ => (laws x).1 _)
        (integral_nonneg fun x => Finset.prod_nonneg fun i _ => (laws x).1 _)
    · exact Filter.Eventually.of_forall fun n => posterior_mono_support π X q laws hmeasq ω n sub
  refine ⟨hz, ?_⟩
  have hmU : MeasurableSet {x | q x ∈ U} :=
    (Measurable.of_eval hmeasq) hU.measurableSet
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at hlim
  refine hlim.congr' ((hω 0).1.mono fun n hD => ?_)
  change 1 - _ / _ = _ / _
  have hpC : {x | q x ∉ U} = {x | q x ∈ U}ᶜ := rfl
  rw [hpC,setIntegral_compl hmU (integrable_likelihood π X q laws hmeasq ω n)]
  field_simp [hD.ne']
  ring

/-- At every finite sample size a prior-null set has zero posterior
mass. This asserts neither the support of a weak limit nor convergence
to a projection of an absent truth. -/
theorem posterior_prior_null {Ω Q : Type*} {A : Type} [MeasurableSpace Q]
    (π : Measure Q) (q : Q → A → ℝ) (X : ℕ → Ω → A) (ω : Ω) (n : ℕ)
    {F : Set Q} (hF : π F = 0) : posterior π q X ω n F = 0 := by
  simp [PosteriorConclusion.posterior,Measure.restrict_eq_zero.mpr hF]

/-! ## §31.1. What an inferential claim must preserve -/

/-- A point claim supported by every completion is fixed by the grounds,
transported across equal-ground re-descriptions, and has exactly the
singleton of all supported outputs as its answer. In particular this
does not give authority to an unsupported point chosen uniformly. -/
theorem inference_norms {X G A : Type*} (grounds : X → G) (value : X → A)
    (g : G) (claim : A) :
    Foundation.MURootAudit.Warrants {x | grounds x = g} (fun x => value x = claim) ↔
    Foundation.MURootAudit.Possibilities {x | grounds x = g} value = {claim} :=
  Foundation.MURootAudit.point_iff _ _ _

/-- The corresponding full report need not assert a point. Presentation
independence is a consequence of having the correct full set on each
individual presentation, with no outside practical requirement. -/
theorem full_inference_norms {X G A : Type*} (grounds : X → G) (value : X → A)
    (R : G → Set A)
    (sound : ∀ g a, a ∈ R g → ∃ x, grounds x = g ∧ value x = a)
    (exhaustive : ∀ x, value x ∈ R (grounds x)) :
    R = fun g => Foundation.MURootAudit.Possibilities {x | grounds x = g} value := by
  funext g
  apply (Foundation.MURootAudit.full_answer_iff _ value (R g)).mp
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨x,hg,hv⟩ := sound g a ha
    exact ⟨x,hg,hv⟩
  · rintro a ⟨x,hg,rfl⟩
    change grounds x = g at hg
    exact hg ▸ exhaustive x

#print axioms compact_transitive
#print axioms fisher_density_change
#print axioms fisher_volume_transport
#print axioms volume_glues
#print axioms normalization
#print axioms reference_answer_cases
#print axioms relabel_reference_family
#print axioms invariant_redescription
#print axioms posterior_mono_support
#print axioms metric_le_two_tv
#print axioms every_neighbourhood_ae
#print axioms posterior_prior_null
#print axioms inference_norms
#print axioms full_inference_norms

end Foundation.ReferenceFamilies
