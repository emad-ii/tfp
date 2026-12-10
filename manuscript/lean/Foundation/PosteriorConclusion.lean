import Foundation.PosteriorPriorIntegration

/-! # The posterior, its rate, and identification (§17.2)
The posterior below is formed from the original likelihoods, not from a
supplied numerator, denominator, distance separation, or convergence bound.
All statistical data enter at this branch, not in the statement of MU. -/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory
open Foundation.Information Foundation.PosteriorKLSupport
open Foundation.PosteriorActualNumerator Foundation.PosteriorDenominator
open Foundation.PosteriorPriorIntegration Foundation.PosteriorObservedSupport

namespace Foundation.PosteriorConclusion
noncomputable section

variable {Ω Q : Type*} {A : Type} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {π : Measure Q} [IsProbabilityMeasure π]

def lawOf (μ : Measure Ω) (X : ℕ → Ω → A) (a : A) : ℝ := μ.real {w | X 0 w = a}

def tv (p q : A → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

def klBall (p : A → ℝ) (q : Q → A → ℝ) (r : ℝ) : Set Q :=
  {x | (∀ a, 0 < p a → 0 < q x a) ∧ finiteKL p (q x) ≤ r}

def likelihood (q : Q → A → ℝ) (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) (x : Q) : ℝ :=
  ∏ i ∈ Finset.range n, q x (X i ω)

def posterior (π : Measure Q) (q : Q → A → ℝ) (X : ℕ → Ω → A) (ω : Ω)
    (n : ℕ) (F : Set Q) : ℝ :=
  (∫ x in F, likelihood q X ω n x ∂π) / (∫ x, likelihood q X ω n x ∂π)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq A] in
theorem measurable_klBall (p : A → ℝ) (q : Q → A → ℝ)
    (hq : ∀ a, Measurable fun x => q x a) (r : ℝ) : MeasurableSet (klBall p q r) := by
  have hs : MeasurableSet {x | ∀ a, 0 < p a → 0 < q x a} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hq a)
  have hk : Measurable (fun x => finiteKL p (q x)) :=
    Finset.measurable_fun_sum _ fun a _ =>
      measurable_const.mul ((measurable_const.div (hq a)).log)
  exact hs.inter (measurableSet_le hk measurable_const)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq A] in
theorem measurable_tv (p : A → ℝ) (q : Q → A → ℝ)
    (hq : ∀ a, Measurable fun x => q x a) : Measurable (fun x => tv p (q x)) :=
  (Finset.measurable_fun_sum _ fun a _ => (measurable_const.sub (hq a)).abs).div_const 2

variable (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
  (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
  (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
  (q : Q → A → ℝ) (hq : ∀ x, IsLaw (q x))
  (hmeasq : ∀ a, Measurable fun x => q x a)

include hmeas hind hid hq hmeasq

/-- The explicit bound for every sufficiently late sample, with the printed
TV radius and constants. Positivity is for the unnormalised evidence. -/
theorem exponential_posterior_ae {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hm : 0 < π.real (klBall (lawOf μ X) q r)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      0 < (∫ x, likelihood q X ω n x ∂π) ∧
      posterior π q X ω n {x | d ≤ tv (lawOf μ X) (q x)} ≤
        (π.real (klBall (lawOf μ X) q r))⁻¹ * Real.exp (-(n:ℝ) * d^2/4 + 2*n*r) := by
  let p := lawOf μ X
  let F := {x | d ≤ tv p (q x)}
  let B := klBall p q r
  change 0 < π.real B at hm
  have hF : MeasurableSet F := measurableSet_le measurable_const (measurable_tv p q hmeasq)
  have hB := measurable_klBall p q hmeasq r
  have hp (a : A) : 0 ≤ p a := measureReal_nonneg
  have hq1 (x : Q) (a : A) : q x a ≤ 1 :=
    (Finset.single_le_sum (f := q x) (fun j _ => (hq x).1 j) (Finset.mem_univ a)).trans_eq (hq x).2
  filter_upwards [uniform_actual_numerator_ae X hmeas hind hid (show 0 < 2*d by positivity),
    uniform_actual_lower_ae X hmeas hind hid hr, observations_in_support_ae X hid] with ω hu hl hobs
  filter_upwards [hu, hl] with n hu hl
  let D := ∏ i ∈ Finset.range n, p (X i ω)
  have hD : 0 < D := Finset.prod_pos fun i _ => hobs i
  let L (x : Q) := ∏ i ∈ Finset.range n, q x (X i ω) / p (X i ω)
  have hL : Integrable L π := integrable_finite_likelihood X ω q p hp (fun x => (hq x).1)
      hq1 hmeasq n
  have hz : 0 ≤ L := fun x => Finset.prod_nonneg fun i _ => div_nonneg ((hq x).1 _) (hp _)
  have hupper (x : Q) (hx : x ∈ F) : L x ≤ Real.exp (-(d^2/4*(n:ℝ))) := by
    have hv : 2*d ≤ ∑ a, |p a - q x a| := by change d ≤ _ / 2 at hx; linarith
    exact (hu (q x) (hq x) hv).trans_eq (congrArg Real.exp (by ring))
  have hlower (x : Q) (hx : x ∈ B) : Real.exp (-(2*r*(n:ℝ))) ≤ L x := by
    simpa only [L, p, lawOf, neg_mul] using hl (q x) (hq x) hx.1 hx.2
  have hb := bounded_support_integrals hF hB hL hz (Real.exp_pos _).le hupper hlower
  have hpos : 0 < ∫ x, L x ∂π := (mul_pos hm (Real.exp_pos _)).trans_le hb.2
  have heq : L = fun x => likelihood q X ω n x / D := by
    funext x
    exact Finset.prod_div_distrib _ _
  have hratio := PosteriorExponentialBound.ratio_le_of_exponential_bounds hm hb.1 hb.2
  rw [heq, integral_div] at hpos
  rw [heq, integral_div, integral_div] at hratio
  have hraw : 0 < ∫ x, likelihood q X ω n x ∂π := (div_pos_iff_of_pos_right hD).mp hpos
  refine ⟨hraw, ?_⟩
  change _ / _ ≤ _
  rw [div_div_div_cancel_right₀ hD.ne'] at hratio
  convert hratio using 3
  ring


/-- Every TV neighbourhood with positive KL-prior support concentrates;
the marginal likelihood is eventually positive, so no division convention
is used to mask a null observation. -/
theorem concentration_ae
    (hprior : ∀ r : ℝ, 0 < r → 0 < π.real (klBall (lawOf μ X) q r))
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂μ, (∀ᶠ n : ℕ in atTop, 0 < ∫ x, likelihood q X ω n x ∂π) ∧
      Tendsto (fun n => posterior π q X ω n {x | d ≤ tv (lawOf μ X) (q x)}) atTop (𝓝 0) := by
  let r := d^2 / 32
  have hr : 0 < r := by dsimp [r]; positivity
  let m := π.real (klBall (lawOf μ X) q r)
  have hm : 0 < m := hprior r hr
  have hc : 0 < d^2/4 - 2*r := by dsimp [r]; nlinarith [sq_pos_of_pos hd]
  have hlin := tendsto_neg_atTop_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have hlim : Tendsto (fun n : ℕ => m⁻¹ * Real.exp (-(n:ℝ)*d^2/4+2*n*r)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => m⁻¹ * Real.exp (-((d^2/4 - 2*r)*(n:ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := m⁻¹)).mul (Real.tendsto_exp_atBot.comp hlin)
    convert hh using 1
    ext n
    congr 2
    ring
  filter_upwards [exponential_posterior_ae X hmeas hind hid q hq hmeasq hd hr hm] with ω hw
  refine ⟨hw.mono fun n hn => hn.1, squeeze_zero' ?_ (hw.mono fun n hn => hn.2) hlim⟩
  exact Filter.Eventually.of_forall fun n => div_nonneg
    (integral_nonneg fun x => Finset.prod_nonneg fun i _ => (hq x).1 _)
    (integral_nonneg fun x => Finset.prod_nonneg fun i _ => (hq x).1 _)

omit hmeas hind hid hq hmeasq [MeasurableSpace Q] [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq A] in
/-- Finiteness and identifiability isolate the true law. The singleton class
is covered without taking a minimum of the empty set. -/
theorem isolated_true_law [Finite Q] (p : A → ℝ) (q : Q → A → ℝ) (t : Q)
    (ht : q t = p) (hid' : ∀ x, q x = p → x = t) :
    ∃ d : ℝ, 0 < d ∧ {x | d ≤ tv p (q x)} = ({t} : Set Q)ᶜ := by
  classical
  let S : Set Q := {t}ᶜ
  have htv (x : Q) (hx : x ∈ S) : 0 < tv p (q x) := by
    have hn : q x ≠ p := fun h => hx (hid' x h)
    have hdiff : ∃ a, p a ≠ q x a := by
      by_contra! he
      exact hn (funext fun a => (he a).symm)
    obtain ⟨a, ha⟩ := hdiff
    exact div_pos ((abs_pos.mpr (sub_ne_zero.mpr ha)).trans_le
      (Finset.single_le_sum (f := fun j => |p j - q x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ a))) (by norm_num)
  obtain ⟨d, hd, hs⟩ : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, d ≤ tv p (q x) := by
    by_cases he : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ := S.exists_min_image (fun x => tv p (q x)) (Set.toFinite _) he
      exact ⟨_, htv x hx, hmin⟩
    · exact ⟨1, one_pos, fun x hx => False.elim (he ⟨x,hx⟩)⟩
  refine ⟨d,hd,Set.ext fun x => ⟨?_,fun hx => hs x hx⟩⟩
  intro h hx
  have he : x = t := hx
  subst x
  have hzero : tv p (q t) = 0 := by simp [ht,tv]
  exact hd.not_ge (le_trans (show d ≤ tv p (q t) from h) hzero.le)

/-- The point-mass clause of §17.2, on the same unnormalised posterior. -/
theorem finite_identifiable_posterior_ae [Finite Q] [MeasurableSingletonClass Q]
    (hprior : ∀ r : ℝ, 0 < r → 0 < π.real (klBall (lawOf μ X) q r))
    (t : Q) (ht : q t = lawOf μ X) (ident : ∀ x, q x = lawOf μ X → x = t) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => posterior π q X ω n {t}) atTop (𝓝 1) := by
  obtain ⟨d, hd, hF⟩ := isolated_true_law (lawOf μ X) q t ht ident
  filter_upwards [concentration_ae X hmeas hind hid q hq hmeasq hprior hd] with ω hw
  rw [hF] at hw
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub hw.2
  rw [sub_zero] at hlim
  refine hlim.congr' (hw.1.mono fun n hD => ?_)
  change 1 - _ / _ = _ / _
  have hI : Integrable (likelihood q X ω n) π := by
    have hq1 (x : Q) (a : A) : q x a ≤ 1 :=
      (Finset.single_le_sum (f := q x) (fun j _ => (hq x).1 j) (Finset.mem_univ a)).trans_eq (hq x).2
    change Integrable (fun x => ∏ i ∈ Finset.range n, q x (X i ω)) π
    simpa only [div_one] using integrable_finite_likelihood (π := π) X ω q
      (fun _ => (1:ℝ)) (fun _ => zero_le_one) (fun x => (hq x).1) hq1 hmeasq n
  rw [setIntegral_compl (measurableSet_singleton _) hI]
  field_simp [hD.ne']
  ring

#print axioms concentration_ae
#print axioms isolated_true_law
#print axioms finite_identifiable_posterior_ae

#print axioms exponential_posterior_ae
end
end Foundation.PosteriorConclusion
