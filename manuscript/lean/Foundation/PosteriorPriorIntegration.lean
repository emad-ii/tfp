import Foundation.PosteriorExponentialBound
import Foundation.PosteriorDenominator

open MeasureTheory Filter ProbabilityTheory
open Foundation.Information Foundation.PosteriorKLSupport Foundation.PosteriorActualNumerator
open Foundation.PosteriorDenominator
open scoped Topology BigOperators ProbabilityTheory

namespace Foundation.PosteriorPriorIntegration

theorem bounded_support_integrals {Q : Type*} [MeasurableSpace Q]
    {π : Measure Q} [IsProbabilityMeasure π] {F B : Set Q}
    (hF : MeasurableSet F) (hB : MeasurableSet B) {L : Q → ℝ}
    (hL : Integrable L π) (hL0 : 0 ≤ L) {upper lower : ℝ} (hu0 : 0 ≤ upper)
    (hu : ∀ q ∈ F, L q ≤ upper) (hl : ∀ q ∈ B, lower ≤ L q) :
    (∫ q in F, L q ∂π) ≤ upper ∧
      π.real B * lower ≤ ∫ q, L q ∂π := by
  constructor
  · have hpoint : L ≤ᵐ[π.restrict F] fun _ => upper :=
      (ae_restrict_mem hF).mono hu
    have hi := integral_mono_of_nonneg (ae_of_all _ hL0) (integrable_const upper) hpoint
    rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul] at hi
    exact hi.trans (mul_le_of_le_one_left hu0 measureReal_le_one)
  · have hpoint : (fun _ => lower) ≤ᵐ[π.restrict B] L :=
      (ae_restrict_mem hB).mono hl
    have hi := integral_mono_ae (integrable_const lower) hL.restrict hpoint
    rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul] at hi
    exact hi.trans (setIntegral_le_integral hL (ae_of_all _ hL0))

/-- An actual integrated posterior ratio tends to zero once the finite-law
bounds hold on a far set and a positive-prior-mass comparison set. -/
theorem integrated_ratio_tendsto_zero {Q : Type*} [MeasurableSpace Q]
    {π : Measure Q} [IsProbabilityMeasure π] {F B : Set Q}
    (hF : MeasurableSet F) (hB : MeasurableSet B) (hm : 0 < π.real B)
    {α β : ℝ} (hgap : β < α)
    (L : ℕ → Q → ℝ) (hL : ∀ n, Integrable (L n) π) (hL0 : ∀ n, 0 ≤ L n)
    (hb : ∀ᶠ n : ℕ in atTop,
      (∀ q ∈ F, L n q ≤ Real.exp (-(α * (n : ℝ)))) ∧
      (∀ q ∈ B, Real.exp (-(β * (n : ℝ))) ≤ L n q)) :
    Tendsto (fun n => (∫ q in F, L n q ∂π) / (∫ q, L n q ∂π)) atTop (𝓝 0) := by
  apply PosteriorExponentialBound.posterior_ratio_tendsto_zero hm hgap
    (fun n => integral_nonneg (hL0 n))
  exact hb.mono fun n h =>
    bounded_support_integrals hF hB (hL n) (hL0 n) (Real.exp_pos _).le h.1 h.2


theorem integrable_finite_likelihood {Ω Q A : Type*} [MeasurableSpace Q]
    {π : Measure Q} [IsProbabilityMeasure π] (X : ℕ → Ω → A) (ω : Ω)
    (q : Q → A → ℝ) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq0 : ∀ x a, 0 ≤ q x a) (hq1 : ∀ x a, q x a ≤ 1)
    (hq : ∀ a, Measurable (fun x => q x a)) (n : ℕ) :
    Integrable (fun x => ∏ i ∈ Finset.range n, q x (X i ω) / p (X i ω)) π := by
  let factors (i : ℕ) (x : Q) := q x (X i ω) / p (X i ω)
  have hmeas (s : Finset ℕ) : Measurable (fun x => ∏ i ∈ s, factors i x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (measurable_const (a := (1 : ℝ)))
    | @insert i s hi ih =>
      have hf : Measurable (factors i) := (hq (X i ω)).div_const (p (X i ω))
      rw [show (fun x => ∏ j ∈ insert i s, factors j x) = factors i * (fun x => ∏ j ∈ s, factors j x) by
        funext x
        simp [Finset.prod_insert hi]]
      exact hf.mul ih
  refine Integrable.of_bound (hmeas _).aestronglyMeasurable
    (∏ i ∈ Finset.range n, (1 : ℝ) / p (X i ω)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
    div_nonneg (hq0 x _) (hp _))]
  gcongr with i hi
  · intro i hi
    exact div_nonneg (hq0 x _) (hp _)
  · exact hp _
  · exact hq1 x _

theorem actual_finite_posterior_ae {Ω Q : Type*} {A : Type}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {π : Measure Q} [IsProbabilityMeasure π]
    (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (q : Q → A → ℝ) (hq : ∀ x, IsLaw (q x))
    (hqmeas : ∀ a, Measurable (fun x => q x a))
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hgap : 2 * δ < ε^2 / 16)
    {F B : Set Q} (hF : MeasurableSet F) (hB : MeasurableSet B) (hm : 0 < π.real B)
    (hfar : ∀ x ∈ F, ε ≤ ∑ a, |μ.real {w | X 0 w = a} - q x a|)
    (hnear : ∀ x ∈ B, (∀ a, 0 < μ.real {w | X 0 w = a} → 0 < q x a) ∧
      finiteKL (fun a => μ.real {w | X 0 w = a}) (q x) ≤ δ) :
    let p : A → ℝ := fun a => μ.real {w | X 0 w = a}
    let L (ω : Ω) (n : ℕ) (x : Q) := ∏ i ∈ Finset.range n, q x (X i ω) / p (X i ω)
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∫ x in F, L ω n x ∂π) / (∫ x, L ω n x ∂π)) atTop (𝓝 0) := by
  dsimp only
  let p : A → ℝ := fun a => μ.real {w | X 0 w = a}
  have hp (a : A) : 0 ≤ p a := measureReal_nonneg
  have hq1 (x : Q) (a : A) : q x a ≤ 1 :=
    (Finset.single_le_sum (f := q x) (fun j _ => (hq x).1 j)
      (Finset.mem_univ a)).trans_eq (hq x).2
  filter_upwards [uniform_actual_numerator_ae X hmeas hind hid he,
    uniform_actual_lower_ae X hmeas hind hid hd] with ω hu hl
  let L (n : ℕ) (x : Q) : ℝ := ∏ i ∈ Finset.range n, q x (X i ω) / p (X i ω)
  apply integrated_ratio_tendsto_zero hF hB hm hgap L
    (integrable_finite_likelihood X ω q p hp (fun x => (hq x).1) hq1 hqmeas)
    (fun n x => Finset.prod_nonneg fun i _ => div_nonneg ((hq x).1 _) (hp _))
  filter_upwards [hu, hl] with n hu hl
  exact ⟨fun x hx => by simpa only [L, neg_mul] using hu _ (hq x) (hfar x hx),
    fun x hx => by simpa only [L, neg_mul] using hl _ (hq x) (hnear x hx).1 (hnear x hx).2⟩

#print axioms actual_finite_posterior_ae
#print axioms bounded_support_integrals
#print axioms integrated_ratio_tendsto_zero
end Foundation.PosteriorPriorIntegration
