import Foundation.MaxEnt
import Foundation.MURootAudit
import Foundation.Method
import Mathlib

/-! # Credal families, decisions and their value
The question is which actions follow *after* a utility or reporting protocol has
been supplied. No utility, cost, reference or sampling model is a consequence of MU. -/

noncomputable section
open MeasureTheory InformationTheory Set
open scoped ENNReal BigOperators ProbabilityTheory
namespace Foundation.DecisionExtensions

open Filter
open scoped Topology Manifold

/-! ## Full answers and resolute reporting (§13) -/

/-- §13.1: equality is fixed by exact reporting even when a point is not.
An explicit selector may choose a member; it cannot turn a nonsingleton
family into a sound and exhaustive singleton report. -/
theorem plural_report {X : Type*} (K R : Set X) (hs : R ⊆ K) (hc : K ⊆ R)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    R = K ∧ ∀ z, R ≠ {z} := by
  refine ⟨Subset.antisymm hs hc, ?_⟩
  rintro z hz
  have h1 := hc hx
  have h2 := hc hy
  rw [hz] at h1 h2
  exact hne (h1.trans h2.symm)

/-- §13.1: a supplied selection restricts to a singleton report without
implying that the original grounds supported only that value. -/
theorem selected_report {A : Type*} (K : Set A) (s : K) :
    K ∩ {s.val} = {s.val} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr s.property)

/-- §13.2: even different presentations of the same permitted states have
the same full report. No agent-specific payoff occurs in this identity. -/
theorem report_ext {X Y A : Type*} (C : Set X) (D : Set Y) (f : X → A) (g : Y → A)
    (hCD : ∀ x ∈ C, ∃ y ∈ D, f x = g y)
    (hDC : ∀ y ∈ D, ∃ x ∈ C, g y = f x) : f '' C = g '' D := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hCD x hx
    exact ⟨y, hy, he.symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, he⟩ := hDC y hy
    exact ⟨x, hx, he.symm⟩

/-- §13.3: on the finite-divergence branch, retaining all minimisers of the
extended cost is identical to minimising real KL on the dominated face. -/
theorem resolute_face {I : Type*} [Fintype I] (m : I → ℝ) (K : Set (I → ℝ))
    (hfin : ∃ q ∈ K, Information.Dominated q m) :
    Information.minimizers (fun q => Information.updateCost q m) K =
      Information.completions m K := by
  classical
  obtain ⟨w, hw, hd⟩ := hfin
  ext q
  constructor
  · rintro ⟨hq, hmin⟩
    have hdq : Information.Dominated q m := by
      by_contra hn
      have hle := hmin w hw
      dsimp only at hle
      rw [Information.updateCost_infinite hn, Information.updateCost_finite hd] at hle
      exact (not_le_of_gt (WithTop.coe_lt_top _)) hle
    refine ⟨⟨hq, hdq⟩, ?_⟩
    rintro r ⟨hr, hdr⟩
    have hle := hmin r hr
    simpa only [Information.updateCost_finite hdq, Information.updateCost_finite hdr,
      WithTop.coe_le_coe] using hle
  · rintro ⟨⟨hq,hdq⟩, hmin⟩
    refine ⟨hq, fun r hr => ?_⟩
    by_cases hdr : Information.Dominated r m
    · simpa only [Information.updateCost_finite hdq, Information.updateCost_finite hdr,
        WithTop.coe_le_coe] using hmin r ⟨hr, hdr⟩
    · dsimp only
      rw [Information.updateCost_infinite hdr]
      exact le_top

/-- §13.3: an attained unique answer really is a singleton set. -/
theorem resolute_singleton {I : Type*} [Fintype I] {m : I → ℝ} {K : Set (I → ℝ)}
    (hm : Information.IsLaw m) (hlaw : ∀ q ∈ K, Information.IsLaw q)
    (hc : IsClosed K) (hv : Convex ℝ K)
    (hfin : ∃ q ∈ K, Information.Dominated q m) :
    ∃ q, Information.completions m K = {q} := by
  rw [← resolute_face m K hfin]
  obtain ⟨q,hq,hu⟩ := Information.existsUnique_kl_projection hm hlaw hc hv hfin
  exact ⟨q, Set.ext fun r => ⟨hu r, fun he => (Set.mem_singleton_iff.mp he) ▸ hq⟩⟩

/-- A finite reference on the simplex need not have unit total mass. Its
positive normalization is only a change of comparison units, not a selector. -/
theorem resolute_finite_reference {I : Type*} [Fintype I] {m : I → ℝ} {K : Set (I → ℝ)}
    (hm : ∀ i, 0 ≤ m i) (hlaw : ∀ q ∈ K, Information.IsLaw q)
    (hc : IsClosed K) (hv : Convex ℝ K) (hfin : ∃ q ∈ K, Information.Dominated q m) :
    ∃ q, Information.completions m K = {q} := by
  classical
  obtain ⟨w,hw,hd⟩ := hfin
  have hpos : ∃ i, 0 < m i := by
    by_contra! h
    have hz (i) : w i = 0 := by
      by_contra hn
      exact (hd i hn) (le_antisymm (h i) (hm i))
    have hone := (hlaw w hw).2
    simp [hz] at hone
  obtain ⟨i, hi⟩ := hpos
  let mass := ∑ j, m j
  have ht : 0 < mass := hi.trans_le (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i))
  have hn : Information.IsLaw (fun j => mass⁻¹ * m j) :=
    ⟨fun j => mul_nonneg (inv_nonneg.mpr ht.le) (hm j), by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ ht.ne'⟩
  have hs : Information.Dominated w (fun j => mass⁻¹ * m j) :=
    fun j hw => mul_ne_zero (inv_ne_zero ht.ne') (hd j hw)
  rw [← Information.completions_scale m K hlaw (inv_pos.mpr ht)]
  exact resolute_singleton hn hlaw hc hv ⟨w, hw, hs⟩

/-- §13.3's finite-divergence condition alone does not make a point.
Both degenerate binary laws minimise relative entropy to the same normalized
uniform reference on their two-point, nonconvex feasible family. -/
theorem resolute_reference_can_tie :
    let a : Bool → ℝ := fun i => if i then 1 else 0
    let b : Bool → ℝ := fun i => if i then 0 else 1
    let m : Bool → ℝ := fun _ => 1/2
    a ≠ b ∧ Information.IsLaw m ∧ Information.IsLaw a ∧ Information.IsLaw b ∧
      Information.completions m {a,b} = {a,b} := by
  dsimp only
  let a : Bool → ℝ := fun i => if i then 1 else 0
  let b : Bool → ℝ := fun i => if i then 0 else 1
  let m : Bool → ℝ := fun _ => 1/2
  have ha : Information.Dominated a m := by intro i _; norm_num [m]
  have hb : Information.Dominated b m := by intro i _; norm_num [m]
  have he : Information.kl a m = Information.kl b m := by simp [Information.kl,a,b,m]
  change a ≠ b ∧ Information.IsLaw m ∧ Information.IsLaw a ∧ Information.IsLaw b ∧
    Information.completions m {a,b} = {a,b}
  refine ⟨fun h => by simpa [a,b] using congrFun h true, ?_, ?_, ?_, ?_⟩
  · norm_num [Information.IsLaw,m,Fintype.sum_bool]
  · norm_num [Information.IsLaw,a,Fintype.sum_bool,Bool.forall_bool]
  · norm_num [Information.IsLaw,b,Fintype.sum_bool,Bool.forall_bool]
  ext q
  refine ⟨fun h => h.1.1, ?_⟩
  intro h
  rcases (Set.mem_insert_iff.mp h) with h|h <;> have h' : q = _ := h <;> subst q
  · refine ⟨⟨Set.mem_insert _ _,ha⟩, fun r hr => ?_⟩
    rcases Set.mem_insert_iff.mp hr.1 with rfl|hrb
    · exact le_rfl
    · exact (Set.mem_singleton_iff.mp hrb) ▸ he.le
  · refine ⟨⟨Set.mem_insert_of_mem _ rfl,hb⟩, fun r hr => ?_⟩
    rcases Set.mem_insert_iff.mp hr.1 with rfl|hrb
    · exact he.ge
    · exact (Set.mem_singleton_iff.mp hrb) ▸ le_rfl

/-! ## Decisions with supplied comparisons (§14.1–4) -/

/-- §14.1: the variational identity on the genuine measure-theoretic domain.
The finiteness conclusion prevents `ENNReal.toReal` from hiding infinite KL. -/
theorem choice_identity {X : Type*} [MeasurableSpace X]
    (μ ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (V : X → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (he : Integrable (fun x => Real.exp (V x / τ)) μ)
    (hcost : klDiv ρ μ ≠ ⊤) (hV : Integrable V ρ) :
    let T := μ.tilted (fun x => V x / τ)
    klDiv ρ T ≠ ⊤ ∧
      (∫ x, V x ∂ρ) - τ * (klDiv ρ μ).toReal =
      τ * Real.log (∫ x, Real.exp (V x / τ) ∂μ) - τ * (klDiv ρ T).toReal := by
  dsimp only
  let f := fun x => V x / τ
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted he
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hcost
  have hft : Integrable f ρ := hV.div_const τ
  have ht := hac.trans (absolutelyContinuous_tilted he)
  have hti := integrable_llr_tilted_right hac hft hi he
  refine ⟨klDiv_ne_top ht hti, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), toReal_klDiv_of_measure_eq ht (by simp),
    integral_llr_tilted_right hac hft he hi]
  dsimp only [f]
  rw [integral_div]
  field_simp [hτ.ne']
  ring

/-- The candidate tilt is itself inside the stated finite-cost domain. -/
theorem choice_attained {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (V : X → ℝ) {τ : ℝ}
    (he : Integrable (fun x => Real.exp (V x / τ)) μ)
    (hve : Integrable (fun x => Real.exp (V x / τ) * V x) μ) :
    let T := μ.tilted (fun x => V x / τ)
    IsProbabilityMeasure T ∧ Integrable V T ∧ klDiv T μ ≠ ⊤ := by
  let f := fun x => V x / τ
  let T := μ.tilted f
  have hT : IsProbabilityMeasure T := isProbabilityMeasure_tilted he
  have hi : Integrable V T := (integrable_tilted_iff he V).2 hve
  have hac : T ≪ μ := tilted_absolutelyContinuous μ f
  have hid : llr T μ =ᵐ[T] fun x => f x - Real.log (∫ x, Real.exp (f x) ∂μ) :=
    hac.ae_le (log_rnDeriv_tilted_left_self he)
  have hll : Integrable (llr T μ) T := ((hi.div_const τ).sub (integrable_const _)).congr hid.symm
  exact ⟨hT, hi, klDiv_ne_top hac hll⟩

/-- §14.1: equality in the variational upper bound is attained exactly at
the tilt (equality of measures, not equality of chosen density versions). -/
theorem choice_optimal {X : Type*} [MeasurableSpace X] (μ ρ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (V : X → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (he : Integrable (fun x => Real.exp (V x / τ)) μ)
    (hcost : klDiv ρ μ ≠ ⊤) (hV : Integrable V ρ) :
    let v := (∫ x, V x ∂ρ) - τ * (klDiv ρ μ).toReal
    let u := τ * Real.log (∫ x, Real.exp (V x / τ) ∂μ)
    v ≤ u ∧ (v = u ↔ ρ = μ.tilted (fun x => V x / τ)) := by
  dsimp only
  let T := μ.tilted (fun x => V x / τ)
  have : IsProbabilityMeasure T := isProbabilityMeasure_tilted he
  obtain ⟨hfin, h⟩ := choice_identity μ ρ V hτ he hcost hV
  rw [h]
  refine ⟨sub_le_self _ (mul_nonneg hτ.le ENNReal.toReal_nonneg), ?_⟩
  rw [sub_eq_self, mul_eq_zero, or_iff_right hτ.ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left hfin, klDiv_eq_zero_iff]

/-- §14.2: restriction can only remove support; the finite-value tilt
retains precisely the null sets of each unrestricted comparison measure. -/
theorem choice_support {X : Type*} [MeasurableSpace X] (μ : Measure X) (V : X → ℝ)
    {τ : ℝ} (he : Integrable (fun x => Real.exp (V x / τ)) μ) (B : Set X) :
    (μ.tilted (fun x => V x / τ) ≪ μ) ∧ (μ ≪ μ.tilted (fun x => V x / τ)) ∧
    ((μ.restrict B).tilted (fun x => V x / τ) ≪ μ) := by
  refine ⟨tilted_absolutelyContinuous _ _, absolutelyContinuous_tilted he, ?_⟩
  exact (tilted_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- §14.2: hard exclusion is exactly a zero weight outside the allowed
set, with the normalization taken *on* that set. -/
theorem restricted_choice_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) {B : Set X} (hB : MeasurableSet B) :
    (μ.restrict B).tilted f = μ.withDensity (B.indicator fun x =>
      ENNReal.ofReal (Real.exp (f x) / ∫ z in B, Real.exp (f z) ∂μ)) := by
  rw [Measure.tilted, withDensity_indicator hB]

/-- §14.3: the comparison law depends on the value *in cost units*. Distinct
input triples need not yield distinct output measures: rescaling both units
by the same nonzero factor preserves the whole distribution. -/
theorem choice_change_of_units {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (V : X → ℝ) (τ c : ℝ) (hc : c ≠ 0) :
    μ.tilted (fun x => (c * V x) / (c * τ)) = μ.tilted (fun x => V x / τ) := by
  congr 1
  funext x
  exact mul_div_mul_left _ _ hc

/-- The strict part of the product order is *not* strict improvement at
every prior. It is a weak improvement at every prior and a strict one
somewhere. This equivalence includes an infinite credal family. -/
theorem dominates_iff {P : Type*} (v w : P → ℝ) :
    v < w ↔ (∀ p, v p ≤ w p) ∧ ∃ p, v p < w p := by
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    by_contra! hn
    exact h.not_ge hn
  · rintro ⟨hle,p,hp⟩
    exact lt_of_le_not_ge hle (fun h => hp.not_ge (h p))

/-- §14.4: payoffs indexed by the permitted probability states.
Every finite menu has an undominated action weakly above the original
one on every state. If the old action is dominated, an undominated
action strictly improves on it in at least one state. -/
theorem undominated_above {A P : Type*} [Finite A] (v : A → P → ℝ) (a : A) :
    ∃ b, v a ≤ v b ∧ (∀ c, v b ≤ v c → v c ≤ v b) ∧
      ((∃ c, v a < v c) → v a < v b) := by
  obtain ⟨y, hy, hym⟩ := (Set.finite_range v).exists_le_maximal (mem_range_self a)
  obtain ⟨b, rfl⟩ := hym.1
  have hm (c) : v b ≤ v c → v c ≤ v b := hym.2 (mem_range_self c)
  refine ⟨b, hy, hm, ?_⟩
  rintro ⟨c, hc⟩
  exact lt_of_le_not_ge hy fun hba => hc.not_ge ((hm c (hba.trans hc.le)).trans hba)

/-- §14.4: if the set of undominated actions has a unique member, it
credally dominates every other action; ties in payoff are not discarded. -/
theorem unique_undominated {A P : Type*} [Finite A] (v : A → P → ℝ) (a₀ : A)
    (hu : ∀ b, (∀ c, v b ≤ v c → v c ≤ v b) ↔ b = a₀) :
    ∀ a, a ≠ a₀ → v a < v a₀ := by
  intro a hne
  obtain ⟨b, hab, hb, hstrict⟩ := undominated_above v a
  have he := (hu b).1 hb
  subst b
  apply hstrict
  by_contra! hn
  apply hne
  exact (hu a).1 (fun c hle => by by_contra h; exact hn c (lt_of_le_not_ge hle h))

/-! ## Temperature limits and the local score (§14.5–6) -/

/-- §14.5: at high temperature every finite reference, including one with
zero coordinates, returns to its own normalized law. -/
theorem warm_limit {I : Type*} [Fintype I] (m V : I → ℝ) (hm : (∑ i, m i) ≠ 0) (i : I) :
    Tendsto (fun t : ℝ => Information.tilt m (fun j => V j / t) i)
      atTop (𝓝 (m i / ∑ j, m j)) := by
  have h (j : I) : Tendsto (fun t : ℝ => m j * Real.exp (V j / t)) atTop (𝓝 (m j)) := by
    simpa using tendsto_const_nhds.mul
      ((Real.continuous_exp.continuousAt (x := (0:ℝ))).tendsto.comp
        (tendsto_const_nhds.div_atTop ((tendsto_id : Tendsto id atTop (atTop : Filter ℝ)))))
  apply (h i).div _ hm
  exact tendsto_finsetSum _ (fun j _ => h j)

/-- Subtracting a common score before exponentiating leaves the normalized
law unchanged, including at a tied maximum. -/
private theorem center_tilt {I : Type*} [Fintype I] (m V : I → ℝ) (M t : ℝ) (i : I) :
    Information.tilt m (fun j => (V j-M)/t) i =
    Information.tilt m (fun j => V j/t) i := by
  unfold Information.tilt Information.partition
  simp_rw [sub_div, Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Real.exp_ne_zero _) _ _

/-- The upper support value invoked in the cold limit exists; an off-support
action of arbitrarily large value has no effect. -/
theorem support_top {I : Type*} [Fintype I] (m V : I → ℝ) (hm : ∀ j, 0 ≤ m j)
    (ht : 0 < ∑ j, m j) : ∃ k, 0 < m k ∧ ∀ j, 0 < m j → V j ≤ V k := by
  classical
  let s := Finset.univ.filter fun j => 0 < m j
  have hs : s.Nonempty := by
    by_contra h
    have hzero (j : I) : m j = 0 := by
      apply le_antisymm _ (hm j)
      by_contra! hp
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
    simp [hzero] at ht
  obtain ⟨k,hk,hmax⟩ := s.exists_max_image V hs
  exact ⟨k, (Finset.mem_filter.mp hk).2, fun j hp => hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)⟩

/-- §14.5: if M is the attained top score on the positive support, the
normalised surviving weights are exactly the original weights on the tie. -/
theorem cold_limit {I : Type*} [Fintype I] (m V : I → ℝ) (hm : ∀ j, 0 ≤ m j)
    (M : ℝ) (hM : ∀ j, 0 < m j → V j ≤ M) (ha : ∃ j, 0 < m j ∧ V j = M) (i : I) :
    Tendsto (fun t : ℝ => Information.tilt m (fun j => V j / t) i)
      (𝓝[>] 0) (𝓝 ((if V i = M then m i else 0) /
        ∑ j, if V j = M then m j else 0)) := by
  classical
  let w (j : I) := if V j = M then m j else 0
  have hw (j : I) : 0 ≤ w j := by dsimp [w]; split <;> first | exact hm _ | exact le_rfl
  obtain ⟨k,hk,he⟩ := ha
  have htot : 0 < ∑ j, w j := (show 0 < w k by simpa [w,he] using hk).trans_le
    (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ k))
  have h (j : I) : Tendsto (fun t : ℝ => m j * Real.exp ((V j-M)/t))
      (𝓝[>] 0) (𝓝 (w j)) := by
    by_cases ht : V j = M
    · simp [w,ht]
    by_cases hz : m j = 0
    · simp [w,ht,hz]
    have hneg : V j - M < 0 := sub_neg.mpr ((hM j ((hm j).lt_of_ne' hz)).lt_of_ne ht)
    have hd : Tendsto (fun t : ℝ => (V j-M)/t) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv, mul_comm] using tendsto_inv_nhdsGT_zero.atTop_mul_const_of_neg hneg
    simpa [w,ht] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hd)
  simp_rw [← center_tilt m V M]
  exact (h i).div (tendsto_finsetSum _ (fun j _ => h j)) htot.ne'

/-- §14.6: a chosen smooth representative of the reference density provides
a representative of the tilted density. Only this version is differentiated,
rather than an arbitrary almost-everywhere modification of a density. -/
theorem score_density_version {X : Type*} [MeasurableSpace X]
    (μ vol : Measure X) [SigmaFinite μ] [SigmaFinite vol] (b V : X → ℝ) (τ : ℝ)
    (hb : (fun x => (μ.rnDeriv vol x).toReal) =ᵐ[vol] b) (hV : Measurable V) :
    (fun x => ((μ.tilted (fun z => V z/τ)).rnDeriv vol x).toReal) =ᵐ[vol]
      fun x => (b x * Real.exp (V x/τ)) / (∫ z, Real.exp (V z/τ) ∂μ) := by
  filter_upwards [toReal_rnDeriv_tilted_left μ ((hV.div_const τ).aemeasurable),hb] with x h1 h2
  rw [h1,h2]
  ring

/-- §14.6: compute the differential before raising its index. For the metric
gradient take `sharp` to be the Riemannian inverse metric at the point.
This works on a general manifold and uses no global choice of coordinates. -/
theorem score {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [AddCommGroup G] [Module ℝ G] (x : M) (b V : M → ℝ)
    {τ Z : ℝ} (hZ : 0 < Z) (hb : ∀ y, 0 < b y)
    (hdb : MDifferentiableAt I 𝓘(ℝ) b x)
    (hv : MDifferentiableAt I 𝓘(ℝ) V x)
    (sharp : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] G) :
    sharp (mfderiv I 𝓘(ℝ) (fun y => Real.log (b y * Real.exp (V y/τ) / Z)) x) =
      sharp (mfderiv I 𝓘(ℝ) (fun y => Real.log (b y)) x) +
        τ⁻¹ • sharp (mfderiv I 𝓘(ℝ) V x) := by
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.log (b y)) x :=
    (Real.differentiableAt_log (hb x).ne').mdifferentiableAt.comp x hdb
  let l := fun y => Real.log (b y)
  have he : (fun y => Real.log (b y * Real.exp (V y / τ) / Z)) =
      (l + τ⁻¹ • V) - fun _ => Real.log Z := by
    funext y
    change Real.log (b y * Real.exp (V y / τ) / Z) =
      Real.log (b y) + τ⁻¹ * V y - Real.log Z
    rw [Real.log_div (mul_pos (hb y) (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul (hb y).ne' (Real.exp_ne_zero _), Real.log_exp, div_eq_inv_mul]
  let d : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) l x
  let e : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) V x
  have hh : HasMFDerivAt I 𝓘(ℝ) ((l + τ⁻¹ • V) - fun _ => Real.log Z) x
      ((d + τ⁻¹ • e) - 0 : TangentSpace I x →L[ℝ] ℝ) :=
    (hd.hasMFDerivAt.add (hv.hasMFDerivAt.const_smul _)).sub (hasMFDerivAt_const _ _)
  have hh' : HasMFDerivAt I 𝓘(ℝ) ((l + τ⁻¹ • V) - fun _ => Real.log Z) x
      (d + τ⁻¹ • e : TangentSpace I x →L[ℝ] ℝ) := by simpa only [sub_zero] using hh
  rw [he]
  exact (congrArg sharp hh'.mfderiv).trans ((map_add ..).trans (congrArg _ (map_smul sharp τ⁻¹ e)))

/-! ## Belief, inferential standards and the value of a signal (§§30–32) -/

/-- §30.1: for *any* fixed probability measure the same evidence can support
different unique optimal actions. Utilities, not the belief measure, vary. -/
theorem same_belief_different_actions {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] :
    ∃ U W : Bool → X → ℝ,
      (∀ a, (∫ x, U a x ∂P) ≤ ∫ x, U true x ∂P) ∧
      (∀ a, (∫ x, W a x ∂P) ≤ ∫ x, W false x ∂P) ∧
      (∫ x, U false x ∂P) < (∫ x, U true x ∂P) ∧
      (∫ x, W true x ∂P) < ∫ x, W false x ∂P := by
  refine ⟨fun a _ => if a = true then 1 else 0, fun a _ => if a = false then 1 else 0, ?_⟩
  simp [Bool.forall_bool]

/-- §31.1, extensional content. Given explicit grounds, exact dependence
on them is equivalent to a unique rule on the quotient by equal grounds.
When an answer is presented as both sound and complete it equals the full
supported set. Calling a false answer an inference does not make it valid. -/
theorem constitutive_criteria {D G A : Type} (ground : D → G) (read : D → A)
    (P : Method.Problem) (R : Set (Quotient P.same)) :
    ((∀ x y, ground x = ground y → read x = read y) ∧ P.Sound R ∧ P.Exhaustive R) ↔
      (∃ h : Quot (fun x y => ground x = ground y) → A,
        (∀ z, h (Quot.mk _ z) = read z) ∧
        ∀ k : Quot (fun x y => ground x = ground y) → A,
          (∀ z, k (Quot.mk _ z) = read z) → k = h) ∧ R = P.fullAnswer := by
  rw [LawOfPhysics.Method.invariant_iff_unique_factor, P.complete_iff]

/-- §32.1: the optional signal is its sub-σ-algebra. The signal and state
need not be finite; only the action menu is finite. The pointwise finite
maximum is integrable and both displayed maxima are actual finite suprema. -/
theorem signal_value {Ω A : Type*} [m : MeasurableSpace Ω] [Fintype A] [Nonempty A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : MeasurableSpace Ω} (hs : s ≤ m)
    (u : A → Ω → ℝ) (_hu : ∀ a, Integrable (u a) μ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a => ∫ x, u a x ∂μ) ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun a => μ[u a | s] x) ∂μ := by
  let v (a : A) := μ[u a | s]
  have hi : Integrable (Finset.univ.sup' Finset.univ_nonempty v) μ :=
    Finset.sup'_induction (p := fun f => Integrable f μ) Finset.univ_nonempty v (fun _ h _ k => h.sup k)
      (fun _ _ => integrable_condExp)
  rw [Finset.sup'_le_iff]
  intro a _
  calc
    (∫ x, u a x ∂μ) = ∫ x, v a x ∂μ := (integral_condExp hs).symm
    _ ≤ ∫ x, (Finset.univ.sup' Finset.univ_nonempty v) x ∂μ :=
      integral_mono integrable_condExp hi (Finset.le_sup' v (Finset.mem_univ a))
    _ = _ := by simp [v]

/-- §32.2: exact preference, indifference and rejection at a fixed inquiry price. -/
theorem inquiry_price (V₀ V₁ c : ℝ) :
    (V₀ < V₁ - c ↔ c < V₁ - V₀) ∧ (V₁ - c < V₀ ↔ V₁ - V₀ < c) ∧
      (V₁ - c = V₀ ↔ V₁ - V₀ = c) := by
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

/-! ## Kernel dependency audit -/

#print axioms plural_report
#print axioms selected_report
#print axioms report_ext
#print axioms resolute_face
#print axioms resolute_singleton
#print axioms resolute_finite_reference
#print axioms resolute_reference_can_tie
#print axioms choice_identity
#print axioms choice_attained
#print axioms choice_optimal
#print axioms choice_support
#print axioms restricted_choice_density
#print axioms choice_change_of_units
#print axioms dominates_iff
#print axioms undominated_above
#print axioms unique_undominated
#print axioms warm_limit
#print axioms support_top
#print axioms cold_limit
#print axioms score_density_version
#print axioms score
#print axioms same_belief_different_actions
#print axioms constitutive_criteria
#print axioms signal_value
#print axioms inquiry_price

end Foundation.DecisionExtensions
