import Mathlib

/-! # Exponential form on an arbitrary measurable space

A finite list of integrable moment observables leaves an infinite-dimensional
space of bounded tests. Relative perturbations preserve the exact constraints.
The elementary log bound supplies the needed quadratic error without an
interchange of a derivative and an integral. -/

noncomputable section
open MeasureTheory InformationTheory Filter
open scoped ENNReal BigOperators Topology
namespace Foundation.GeneralProjection

variable {X : Type*} [MeasurableSpace X]

private theorem bounded_mul_integrable {P : Measure X} {u v : X → ℝ}
    (hu : Measurable u) {B : ℝ} (hb : ∀ x, |u x| ≤ B) (hv : Integrable v P) :
    Integrable (fun x => u x * v x) P :=
  hv.bdd_mul hu.aestronglyMeasurable (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem bounded_integrable {P : Measure X} [IsFiniteMeasure P] {u : X → ℝ}
    (hu : Measurable u) {B : ℝ} (hb : ∀ x, |u x| ≤ B) : Integrable u P :=
  Integrable.of_bound hu.aestronglyMeasurable B (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem scale_integral {P : Measure X} {h g : X → ℝ} {t : ℝ}
    (hg : Integrable g P) (hhg : Integrable (fun x => h x * g x) P) :
    ∫ x, (1+t*h x)*g x ∂P = (∫ x, g x ∂P) + t * ∫ x, h x * g x ∂P := by
  simp_rw [add_mul, one_mul, mul_assoc]
  rw [integral_add hg (hhg.const_mul _), integral_const_mul]

/-- The objective in a constant-mass variational problem is the measure's
integral of log density. For a finite reference this differs from the
generalized KL by a constant independent of the feasible measure. -/
def entropyCost (Q μ : Measure X) : ℝ := ∫ x, llr Q μ x ∂Q

structure Feasible {J : Type*} (μ : Measure X) (f : J → X → ℝ) (c : J → ℝ)
    (Q : Measure X) : Prop where
  law : IsProbabilityMeasure Q
  supported : Q ≪ μ
  finiteCost : Integrable (llr Q μ) Q
  measured : ∀ j, Integrable (f j) Q
  moments : ∀ j, (∫ x, f j x ∂Q) = c j

private theorem perturbation_bound {J : Type*} {P μ : Measure X} [IsProbabilityMeasure P]
    [SigmaFinite μ] {f : J → X → ℝ} {c : J → ℝ} (hP : Feasible μ f c P)
    (h : X → ℝ) (hm : Measurable h) {B t : ℝ} (hb : ∀ x, |h x| ≤ B)
    (ht : |t| * B < 1/2)
    (h0 : (∫ x, h x ∂P) = 0)
    (hF : ∀ j, (∫ x, h x * f j x ∂P) = 0) :
    ∃ Q, Feasible μ f c Q ∧
      entropyCost Q μ ≤ entropyCost P μ +
        t * (∫ x, h x * llr P μ x ∂P) + t^2 * ∫ x, h x * h x ∂P := by
  let d (x : X) := 1+t*h x
  let w (x : X) := ENNReal.ofReal (d x)
  let Q := P.withDensity w
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hw : Measurable w := hd.ennreal_ofReal
  have hbnd (x : X) : |t * h x| < 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)).trans_lt ht
  have hdlo (x : X) : 1/2 ≤ d x := by
    have h := (abs_lt.mp (hbnd x)).1
    dsimp [d]
    linarith
  have hdhi (x : X) : d x ≤ 2 := by
    have h := (abs_lt.mp (hbnd x)).2
    dsimp [d]
    linarith
  have hdpos (x : X) : 0 < d x := (by norm_num : (0:ℝ) < 1/2).trans_le (hdlo x)
  have hdb (x : X) : |d x| ≤ 2 := by rw [abs_of_pos (hdpos x)]; exact hdhi x
  have hwTop : ∀ᵐ x ∂P, w x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hreal (x : X) : (w x).toReal = d x := ENNReal.toReal_ofReal (hdpos x).le
  have hQac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hintd : Integrable d P := bounded_integrable hd hdb
  have hnormal : (∫ x, d x ∂P) = 1 := by
    dsimp [d]
    rw [integral_add (integrable_const _) ((bounded_integrable hm hb).const_mul _),
      integral_const_mul, h0, mul_zero, add_zero]
    simp
  have hlaw : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hintd (ae_of_all _ fun x => (hdpos x).le),hnormal,
      ENNReal.ofReal_one]⟩
  have transfer {g : X → ℝ} (hg : Integrable g P) : Integrable g Q := by
    rw [integrable_withDensity_iff_integrable_smul' hw hwTop]
    simpa only [hreal,smul_eq_mul] using bounded_mul_integrable hd hdb hg
  have integrate (g : X → ℝ) : (∫ x, g x ∂Q) = ∫ x, d x * g x ∂P := by
    simpa only [hreal,smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul hw hwTop g
  have hlmeas : Measurable (fun x => Real.log (d x)) := hd.log
  have hlb (x : X) : |Real.log (d x)| ≤ max |Real.log (1/2)| |Real.log 2| := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) (hdlo x)
    have hr := Real.log_le_log (hdpos x) (hdhi x)
    have hLo : |Real.log (1/2)| ≤ max |Real.log (1/2)| |Real.log 2| := le_max_left _ _
    exact abs_le.mpr ⟨((neg_le_neg hLo).trans (neg_abs_le _)).trans hl,
      hr.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hlint : Integrable (fun x => Real.log (d x)) P := bounded_integrable hlmeas hlb
  have hrn := hP.supported.ae_le (Measure.rnDeriv_withDensity_left_of_absolutelyContinuous
    hP.supported hw.aemeasurable)
  have hllr : llr Q μ =ᵐ[P] fun x => Real.log (d x) + llr P μ x := by
    filter_upwards [hrn, Measure.rnDeriv_pos hP.supported,
      hP.supported.ae_le (Measure.rnDeriv_lt_top P μ)] with x he hposit hfin
    rw [llr, he, ENNReal.toReal_mul, hreal, Real.log_mul (hdpos x).ne'
      ((ENNReal.toReal_pos hposit.ne' hfin.ne).ne')]
    rfl
  have hllrQ : llr Q μ =ᵐ[Q] fun x => Real.log (d x) + llr P μ x := hQac.ae_le hllr
  have hll : Integrable (llr Q μ) Q :=
    (transfer (hlint.add hP.finiteCost)).congr hllrQ.symm
  have hQ : Feasible μ f c Q := ⟨hlaw,hQac.trans hP.supported,hll,
    fun j => transfer (hP.measured j), fun j => by
      rw [integrate, show (fun x => d x * f j x) = (fun x => (1+t*h x)*f j x) from rfl,
        scale_integral (hP.measured j) (bounded_mul_integrable hm hb (hP.measured j)), hF j,
        mul_zero, add_zero, hP.moments j]⟩
  have hlogbound (x : X) : d x * Real.log (d x) ≤ t*h x + t^2 * (h x * h x) := by
    have hl := Real.log_le_sub_one_of_pos (hdpos x)
    calc
      _ ≤ d x * (d x-1) := mul_le_mul_of_nonneg_left hl (hdpos x).le
      _ = _ := by dsimp [d]; ring
  have hh := bounded_integrable (P := P) hm hb
  have hh2 := bounded_mul_integrable hm hb hh
  have hs : (∫ x, d x * Real.log (d x) ∂P) ≤ t^2 * ∫ x, h x * h x ∂P := by
    have hi := integral_mono (bounded_mul_integrable hd hdb hlint)
      ((hh.const_mul t).add (hh2.const_mul (t^2))) hlogbound
    change (∫ x, d x * Real.log (d x) ∂P) ≤ ∫ x, t*h x + t^2*(h x*h x) ∂P at hi
    rw [integral_add (hh.const_mul _) (hh2.const_mul _), integral_const_mul,
      integral_const_mul,h0,mul_zero,zero_add] at hi
    exact hi
  refine ⟨Q,hQ,?_⟩
  unfold entropyCost
  rw [integral_congr_ae hllrQ, integrate]
  simp_rw [mul_add]
  rw [integral_add (bounded_mul_integrable hd hdb hlint)
      (bounded_mul_integrable hd hdb hP.finiteCost),
    show (fun x => d x * llr P μ x) = (fun x => (1+t*h x)*llr P μ x) from rfl,
    scale_integral hP.finiteCost (bounded_mul_integrable hm hb hP.finiteCost)]
  linarith

/-- A first variation proved via an elementary quadratic upper bound. Both
signs of every bounded relative perturbation are admissible near zero. -/
theorem bounded_stationarity {J : Type*} {P μ : Measure X} [SigmaFinite μ]
    {f : J → X → ℝ} {c : J → ℝ} (hP : Feasible μ f c P)
    (hmin : ∀ Q, Feasible μ f c Q → entropyCost P μ ≤ entropyCost Q μ)
    (h : X → ℝ) (hm : Measurable h) (hb : ∃ B, ∀ x, |h x| ≤ B)
    (h0 : (∫ x, h x ∂P) = 0)
    (hF : ∀ j, (∫ x, h x * f j x ∂P) = 0) :
    ∫ x, h x * llr P μ x ∂P = 0 := by
  have := hP.law
  obtain ⟨B,hB⟩ := hb
  let a := ∫ x, h x * llr P μ x ∂P
  let b := ∫ x, h x * h x ∂P
  let v (t : ℝ) := t*a + t^2*b
  have hc : ContinuousAt (fun t : ℝ => |t| * B) 0 := by fun_prop
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| * B < 1/2 :=
    hc.tendsto.eventually (eventually_lt_nhds (by simp))
  have hloc : IsLocalMin v 0 := by
    filter_upwards [hsmall] with t ht
    obtain ⟨Q,hQ,h⟩ := perturbation_bound hP h hm hB ht h0 hF
    have hh := hmin Q hQ
    change v 0 ≤ v t
    simp only [v,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    dsimp only [a,b]
    linarith
  have hder : HasDerivAt v a 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const a).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const b)
    have hv : v = (fun y => y * a) + fun y => y ^ 2 * b := rfl
    rw [hv]
    simpa only [zero_pow (by decide : (1:ℕ) ≠ 0), Nat.reduceSub, Nat.cast_ofNat,
      mul_zero, zero_mul, mul_one, add_zero, id_eq, one_mul] using h
  exact hloc.hasDerivAt_eq_zero hder

/-- Bounded measurable real test functions form a vector space, with no
norm-completeness claim required for the annihilator argument. -/
def testSpace (X : Type*) [MeasurableSpace X] : Submodule ℝ (X → ℝ) where
  carrier := {h | Measurable h ∧ ∃ B, ∀ x, |h x| ≤ B}
  zero_mem' := ⟨measurable_const,0,by simp⟩
  add_mem' := by
    rintro u v ⟨hu,B,hB⟩ ⟨hv,C,hC⟩
    refine ⟨hu.add hv,B+C,fun x => ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (hB x) (hC x))
  smul_mem' := by
    rintro t u ⟨hu,B,hB⟩
    refine ⟨hu.const_mul t,|t| * B,fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)

private def measurableIndicator {s : Set X} (hs : MeasurableSet s) : testSpace X :=
  ⟨s.indicator (fun _ => 1),measurable_const.indicator hs,1,fun x => by
    by_cases hx : x ∈ s <;> simp [Set.indicator,hx]⟩

private theorem testProduct {P : Measure X} (g : X → ℝ) (hg : Integrable g P) (h : testSpace X) :
    Integrable (fun x => h.val x * g x) P := by
  obtain ⟨hm,B,hB⟩ := h.property
  exact bounded_mul_integrable hm hB hg

private def pairing (P : Measure X) (g : X → ℝ) (hg : Integrable g P) :
    testSpace X →ₗ[ℝ] ℝ where
  toFun := fun h => ∫ x, h.val x * g x ∂P
  map_add' := by
    intro u v
    change (∫ x, (u.val x + v.val x) * g x ∂P) =
      (∫ x, u.val x * g x ∂P) + ∫ x, v.val x * g x ∂P
    simp_rw [add_mul]
    exact integral_add (testProduct g hg u) (testProduct g hg v)
  map_smul' := by
    intro t u
    change (∫ x, (t * u.val x) * g x ∂P) = t * ∫ x, u.val x * g x ∂P
    simp only [mul_assoc, integral_const_mul]

private theorem integral_on_test_sum {J : Type*} [Fintype J]
    {P : Measure X} (F : J → X → ℝ) (hf : ∀ j, Integrable (F j) P)
    (a : J → ℝ) (h : testSpace X) :
    (∫ x, h.val x * (∑ j, a j * F j x) ∂P) = ∑ j, a j * ∫ x, h.val x * F j x ∂P := by
  simp_rw [Finset.mul_sum, show ∀ x j, h.val x * (a j * F j x) = a j * (h.val x * F j x) by
    intro x j; ring]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro j _
    exact (testProduct _ (hf j) h).const_mul _

/-- A finite span is detected by bounded measurable tests. The reference
need not be discrete; indicators recover equality almost everywhere. -/
theorem bounded_annihilator {J : Type*} [Fintype J] {P : Measure X}
    (F : J → X → ℝ) (L : X → ℝ)
    (hF : ∀ j, Integrable (F j) P) (hL : Integrable L P)
    (ha : ∀ h : testSpace X, (∀ j, (∫ x, h.val x * F j x ∂P) = 0) →
      (∫ x, h.val x * L x ∂P) = 0) :
    ∃ k : J → ℝ, L =ᵐ[P] fun x => ∑ j, k j * F j x := by
  let A (j : J) := pairing P (F j) (hF j)
  let E := pairing P L hL
  have hKer : ⨅ j, LinearMap.ker (A j) ≤ LinearMap.ker E := by
    intro h hh
    apply ha h
    intro j
    exact (Submodule.mem_iInf _).mp hh j
  obtain ⟨k,hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hKer)
  let G (x : X) := ∑ j, k j * F j x
  have hG : Integrable G P := integrable_finsetSum _ fun j _ => (hF j).const_mul _
  have hD : Integrable (L-G) P := hL.sub hG
  have ht (h : testSpace X) : (∫ x, h.val x * (L x-G x) ∂P) = 0 := by
    have hh := LinearMap.congr_fun hk h
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hh
    change (∑ j, k j * ∫ x, h.val x * F j x ∂P) = ∫ x, h.val x * L x ∂P at hh
    simp_rw [mul_sub]
    rw [integral_sub (testProduct _ hL h) (testProduct _ hG h), integral_on_test_sum F hF k h,
      hh,sub_self]
  have H : (L-G) =ᵐ[P] 0 := by
    apply hD.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    rw [← integral_indicator hs]
    have he : s.indicator (L-G) = fun x => (measurableIndicator hs).val x * (L x-G x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [Set.indicator,hx,measurableIndicator]
    rw [he]
    exact ht (measurableIndicator hs)
  refine ⟨k,?_⟩
  filter_upwards [H] with x hx
  exact sub_eq_zero.mp hx

/-- Positive optimum, finitely many measurable and integrable features:
the log density itself, not merely a score on finite samples, lies in the
finite affine span of the named moments. -/
theorem log_density_affine {J : Type*} [Fintype J] {P μ : Measure X} [SigmaFinite μ]
    {f : J → X → ℝ} {c : J → ℝ} (hP : Feasible μ f c P)
    (hmin : ∀ Q, Feasible μ f c Q → entropyCost P μ ≤ entropyCost Q μ)
    (hpos : μ ≪ P) :
    ∃ a : ℝ, ∃ k : J → ℝ,
      llr P μ =ᵐ[μ] fun x => a + ∑ j, k j * f j x := by
  have := hP.law
  let F : Option J → X → ℝ
    | none => fun _ => 1
    | some j => f j
  have hF (j : Option J) : Integrable (F j) P := by
    cases j with
    | none => exact integrable_const _
    | some j => exact hP.measured j
  have hA (h : testSpace X) (hz : ∀ j, (∫ x, h.val x * F j x ∂P) = 0) :
      (∫ x, h.val x * llr P μ x ∂P) = 0 := by
    apply bounded_stationarity hP hmin h.val h.property.1 h.property.2
    · simpa only [F,mul_one] using hz none
    · intro j
      exact hz (some j)
  obtain ⟨k,hk⟩ := bounded_annihilator F (llr P μ) hF hP.finiteCost hA
  refine ⟨k none,fun j => k (some j),?_⟩
  filter_upwards [hpos.ae_le hk] with x hx
  simpa [F,Fintype.sum_option] using hx

/-- §11.4 on arbitrary measurable spaces. An attained positive optimizer
with finite entropy and finite moments has the exact exponential family
density. The normalizer is proved finite and strictly positive. -/
theorem exponential_family {J : Type*} [Fintype J] {P μ : Measure X} [SigmaFinite μ]
    {f : J → X → ℝ} {c : J → ℝ} (hP : Feasible μ f c P)
    (hmin : ∀ Q, Feasible μ f c Q → entropyCost P μ ≤ entropyCost Q μ)
    (hpos : μ ≪ P) :
    ∃ k : J → ℝ, let u (x : X) := ∑ j, k j * f j x
      ∃ Z : ℝ, 0 < Z ∧ Integrable (fun x => Real.exp (u x)) μ ∧
        Z = (∫ x, Real.exp (u x) ∂μ) ∧
        (fun x => (P.rnDeriv μ x).toReal) =ᵐ[μ] fun x => Real.exp (u x) / Z := by
  have := hP.law
  obtain ⟨a,k,h⟩ := log_density_affine hP hmin hpos
  let u (x : X) := ∑ j, k j * f j x
  have hid : (fun x => Real.exp a * Real.exp (u x)) =ᵐ[μ] fun x => (P.rnDeriv μ x).toReal := by
    filter_upwards [h,exp_llr_of_ac' P μ hpos] with x hx he
    rw [← Real.exp_add, ← he, hx]
  have hRn : Integrable (fun x => (P.rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv
  have hu : Integrable (fun x => Real.exp (u x)) μ := by
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero a)) _).mp (hRn.congr hid.symm)
  have ha : Real.exp a * (∫ x, Real.exp (u x) ∂μ) = 1 := by
    rw [← integral_const_mul,integral_congr_ae hid,Measure.integral_toReal_rnDeriv hP.supported]
    simp
  refine ⟨k,∫ x, Real.exp (u x) ∂μ,?_⟩
  have hZ : 0 < (∫ x, Real.exp (u x) ∂μ) := pos_of_mul_pos_right (ha ▸ zero_lt_one) (Real.exp_pos a).le
  refine ⟨hZ,hu,rfl,?_⟩
  filter_upwards [hid] with x hx
  rw [← hx]
  apply (eq_div_iff hZ.ne').mpr
  linear_combination Real.exp (u x) * ha

/-- A finite reference need not be normalized. The constant-mass
normalization in generalized KL cancels when comparing feasible laws. -/
theorem exponential_family_of_kl_minimum {J : Type*} [Fintype J]
    {P μ : Measure X} [IsFiniteMeasure μ]
    {f : J → X → ℝ} {c : J → ℝ} (hP : Feasible μ f c P)
    (hmin : ∀ Q, Feasible μ f c Q → klDiv P μ ≤ klDiv Q μ)
    (hpos : μ ≪ P) :
    ∃ k : J → ℝ, let u (x : X) := ∑ j, k j * f j x
      ∃ Z : ℝ, 0 < Z ∧ Integrable (fun x => Real.exp (u x)) μ ∧
        Z = (∫ x, Real.exp (u x) ∂μ) ∧
        (fun x => (P.rnDeriv μ x).toReal) =ᵐ[μ] fun x => Real.exp (u x) / Z := by
  apply exponential_family hP _ hpos
  intro Q hQ
  have := hP.law
  have := hQ.law
  have h := ENNReal.toReal_mono (klDiv_ne_top hQ.supported hQ.finiteCost) (hmin Q hQ)
  rw [toReal_klDiv hP.supported hP.finiteCost, toReal_klDiv hQ.supported hQ.finiteCost] at h
  simp only [probReal_univ] at h
  unfold entropyCost
  linarith

#print axioms bounded_stationarity
#print axioms bounded_annihilator
#print axioms log_density_affine
#print axioms exponential_family
#print axioms exponential_family_of_kl_minimum

end Foundation.GeneralProjection
