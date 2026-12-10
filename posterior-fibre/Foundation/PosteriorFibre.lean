import Foundation.PosteriorConclusion

/-! # Posterior determination up to equality of observation laws
On a fibre of the observation law, every likelihood is constant. The posterior
therefore preserves the prior proportions on that fibre at every sample size.
If the true law lies among finitely many distinct laws, posterior mass outside
its fibre vanishes. Finiteness of the hypothesis label space is not required. -/
open MeasureTheory Filter
open ProbabilityTheory (IndepFun IdentDistrib)
open scoped Topology BigOperators ProbabilityTheory
open Foundation.Information Foundation.PosteriorConclusion

namespace Foundation.PosteriorFibre
noncomputable section

variable {Ω Q : Type*} {A : Type} [MeasurableSpace Q]

def fibre (p : A → ℝ) (q : Q → A → ℝ) : Set Q := {x | q x = p}

theorem measurableSet_fibre [Countable A] (p : A → ℝ) (q : Q → A → ℝ)
    (hm : ∀ a, Measurable fun x => q x a) : MeasurableSet (fibre p q) := by
  have e : fibre p q = ⋂ a, {x | q x a = p a} := by
    ext x
    simp [fibre, funext_iff]
  exact e ▸ MeasurableSet.iInter fun a => measurableSet_eq_fun (hm a) measurable_const

omit [MeasurableSpace Q] in
/-- A finite image of laws, even on an infinite label space, supplies a positive
TV gap, including when every label has the same law. -/
theorem isolated_fibre [Fintype A] (p : A → ℝ) (q : Q → A → ℝ)
    (hfin : (Set.range q).Finite) :
    ∃ d : ℝ, 0 < d ∧ {x | d ≤ tv p (q x)} = (fibre p q)ᶜ := by
  let U := Set.range q ∪ {p}
  have : Finite U := (hfin.union (Set.finite_singleton p)).to_subtype
  let t : U := ⟨p, Or.inr rfl⟩
  obtain ⟨d, hd, h⟩ := isolated_true_law p (fun u : U => (u : A → ℝ)) t rfl
    (fun u he => Subtype.ext he)
  refine ⟨d, hd, Set.ext fun x => ?_⟩
  let u : U := ⟨q x, Or.inl ⟨x, rfl⟩⟩
  have h' := Set.ext_iff.mp h u
  change (d ≤ tv p (q x)) ↔ ¬ (u = t) at h'
  exact h'.trans (not_congr Subtype.ext_iff)

omit [MeasurableSpace Q] in
theorem fibre_subset_klBall [Fintype A] (p : A → ℝ) (q : Q → A → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    fibre p q ⊆ klBall p q r := by
  intro x hx
  change q x = p at hx
  change (∀ a, 0 < p a → 0 < q x a) ∧ PosteriorKLSupport.finiteKL p (q x) ≤ r
  rw [hx]
  refine ⟨fun _ ha => ha, ?_⟩
  have hz (a : A) : p a * Real.log (p a / p a) = 0 := by
    by_cases ha : p a = 0 <;> simp [ha]
  simpa only [PosteriorKLSupport.finiteKL, hz, Finset.sum_const_zero] using hr

/-- Positive mass on the true-law fibre implies positive mass on every
positive-radius KL neighbourhood, even if no individual label has prior mass. -/
theorem supports_klBall [Fintype A] (π : Measure Q) [IsProbabilityMeasure π]
    (p : A → ℝ) (q : Q → A → ℝ) (hm : 0 < π.real (fibre p q)) {r : ℝ} (hr : 0 < r) :
    0 < π.real (klBall p q r) :=
  hm.trans_le (measureReal_mono (fibre_subset_klBall p q hr.le))

/-- Exact at every sample size, without independence, convergence, or even
positive evidence. No conditional probability is taken on a null fibre. -/
theorem within_fibre [Countable A] (π : Measure Q) [IsProbabilityMeasure π]
    (p : A → ℝ) (q : Q → A → ℝ) (hm : ∀ a, Measurable fun x => q x a)
    (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) (S : Set Q) (hS : MeasurableSet S)
    (hmass : 0 < π.real (fibre p q)) :
    posterior π q X ω n (S ∩ fibre p q) =
      (π.real (S ∩ fibre p q) / π.real (fibre p q)) * posterior π q X ω n (fibre p q) := by
  let F := fibre p q
  have hF : MeasurableSet F := measurableSet_fibre p q hm
  let c := ∏ i ∈ Finset.range n, p (X i ω)
  have hint (T : Set Q) (hT : MeasurableSet T) (hsub : T ⊆ F) :
      (∫ x in T, likelihood q X ω n x ∂π) = π.real T * c := by
    rw [setIntegral_congr_fun hT (g := fun _ => c) (fun x hx => by
      have eq : q x = p := hsub hx
      simp only [likelihood, eq, c])]
    exact setIntegral_const c
  unfold posterior
  rw [hint _ (hS.inter hF) Set.inter_subset_right, hint _ hF (fun _ h => h)]
  field_simp [hmass.ne']
  ring

/-- The posterior event error relative to the prior conditioned on the fibre
is bounded uniformly by the posterior mass outside the fibre. The bound is
sharp: take S to be its complement. -/
theorem event_error [Fintype A] (π : Measure Q) [IsProbabilityMeasure π]
    (p : A → ℝ) (q : Q → A → ℝ) (laws : ∀ x, IsLaw (q x))
    (hm : ∀ a, Measurable fun x => q x a) (X : ℕ → Ω → A) (ω : Ω) (n : ℕ)
    (hD : 0 < ∫ x, likelihood q X ω n x ∂π)
    (mass : 0 < π.real (fibre p q)) (S : Set Q) (hS : MeasurableSet S) :
    |posterior π q X ω n S - π.real (S ∩ fibre p q) / π.real (fibre p q)| ≤
      posterior π q X ω n (fibre p q)ᶜ := by
  let F := fibre p q
  let P := posterior π q X ω n
  let w := π.real (S ∩ F) / π.real F
  have hF : MeasurableSet F := measurableSet_fibre p q hm
  have hpos (T : Set Q) : 0 ≤ P T := div_nonneg
    (integral_nonneg fun x => Finset.prod_nonneg fun _ _ => (laws x).1 _) hD.le
  have hw : 0 ≤ w := div_nonneg measureReal_nonneg mass.le
  have hw' : w ≤ 1 := (div_le_one mass).2 (measureReal_mono Set.inter_subset_right)
  have hi : Integrable (likelihood q X ω n) π := by
    have hq1 (x : Q) (a : A) : q x a ≤ 1 :=
      (Finset.single_le_sum (f := q x) (fun j _ => (laws x).1 j) (Finset.mem_univ a)).trans_eq (laws x).2
    change Integrable (fun x => ∏ i ∈ Finset.range n, q x (X i ω)) π
    simpa only [div_one] using PosteriorPriorIntegration.integrable_finite_likelihood
      (π := π) X ω q (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun x => (laws x).1) hq1 hm n
  have htotal : P F + P Fᶜ = 1 := by
    dsimp [P, posterior]
    rw [← add_div, integral_add_compl hF hi, div_self hD.ne']
  have hsplit : P S = P (S ∩ F) + P (S ∩ Fᶜ) := by
    have he : (S ∩ F) ∪ (S ∩ Fᶜ) = S := by rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hdis : Disjoint (S ∩ F) (S ∩ Fᶜ) := disjoint_compl_right.mono
      Set.inter_subset_right Set.inter_subset_right
    dsimp [P, posterior]
    rw [← add_div, ← setIntegral_union hdis (hS.inter hF.compl) hi.integrableOn hi.integrableOn, he]
  have hinside : P (S ∩ F) = w * P F := within_fibre π p q hm X ω n S hS mass
  have hrest : P (S ∩ Fᶜ) ≤ P Fᶜ :=
    div_le_div_of_nonneg_right (setIntegral_mono_set hi.integrableOn
      (ae_of_all _ (fun x => Finset.prod_nonneg fun _ _ => (laws x).1 _))
      (ae_of_all _ Set.inter_subset_right)) hD.le
  change |P S - w| ≤ P Fᶜ
  rw [hsplit, hinside, show P F = 1 - P Fᶜ by linarith]
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right hw' (hpos Fᶜ), hpos (S ∩ Fᶜ)],
    by nlinarith [mul_nonneg hw (hpos Fᶜ)]⟩

/-- Exact total variation in its event formulation. The error bound is attained
by the single event of having a false observational law, at every sample with
positive evidence. No finiteness assumption on the set of laws is used here. -/
theorem exact_event_error [Fintype A] (π : Measure Q) [IsProbabilityMeasure π]
    (p : A → ℝ) (q : Q → A → ℝ) (laws : ∀ x, IsLaw (q x))
    (hm : ∀ a, Measurable fun x => q x a) (X : ℕ → Ω → A) (ω : Ω) (n : ℕ)
    (hD : 0 < ∫ x, likelihood q X ω n x ∂π) (mass : 0 < π.real (fibre p q)) :
    IsGreatest (Set.range (fun S : {S : Set Q // MeasurableSet S} =>
      |posterior π q X ω n S - π.real ((S : Set Q) ∩ fibre p q) / π.real (fibre p q)|))
      (posterior π q X ω n (fibre p q)ᶜ) := by
  refine ⟨⟨⟨(fibre p q)ᶜ, (measurableSet_fibre p q hm).compl⟩, ?_⟩, ?_⟩
  · have hp : 0 ≤ posterior π q X ω n (fibre p q)ᶜ := div_nonneg
      (integral_nonneg fun x => Finset.prod_nonneg fun _ _ => (laws x).1 _) hD.le
    simpa only [Set.compl_inter_self, measureReal_empty, zero_div, sub_zero] using abs_of_nonneg hp
  · rintro _ ⟨S, rfl⟩
    exact event_error π p q laws hm X ω n hD mass S S.property

/-- When the observational law has finite image, the full posterior converges
uniformly over all measurable hypothesis events to the prior conditioned on
the true observational fibre. The label space itself can be infinite. -/
theorem finite_image_posterior_ae [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (π : Measure Q) [IsProbabilityMeasure π]
    (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (q : Q → A → ℝ) (laws : ∀ x, IsLaw (q x)) (hm : ∀ a, Measurable fun x => q x a)
    (hfin : (Set.range q).Finite) (mass : 0 < π.real (fibre (lawOf μ X) q)) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S : Set Q, MeasurableSet S →
      |posterior π q X ω n S - π.real (S ∩ fibre (lawOf μ X) q) / π.real (fibre (lawOf μ X) q)| < ε := by
  obtain ⟨d, hd, hgap⟩ := isolated_fibre (lawOf μ X) q hfin
  have hprior := fun r (hr : 0 < r) => supports_klBall π (lawOf μ X) q mass hr
  filter_upwards [concentration_ae X hmeas hind hid q laws hm hprior hd] with ω hω
  rw [hgap] at hω
  intro ε hε
  filter_upwards [hω.1, hω.2.eventually_lt_const hε] with n hn hsmall
  exact fun S hS => (event_error π (lawOf μ X) q laws hm X ω n hn mass S hS).trans_lt hsmall

/-- The same identification boundary has an explicit exponential rate uniform
over all measurable label events. The fixed constant depends on prior mass of
the true fibre, not on the smallest mass of one label. -/
theorem finite_image_exponential_ae [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (π : Measure Q) [IsProbabilityMeasure π]
    (X : ℕ → Ω → A) (hmeas : Measurable (X 0))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (q : Q → A → ℝ) (laws : ∀ x, IsLaw (q x)) (hm : ∀ a, Measurable fun x => q x a)
    (hfin : (Set.range q).Finite) (mass : 0 < π.real (fibre (lawOf μ X) q)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ S : Set Q, MeasurableSet S →
      |posterior π q X ω n S - π.real (S ∩ fibre (lawOf μ X) q) / π.real (fibre (lawOf μ X) q)| ≤
        (π.real (fibre (lawOf μ X) q))⁻¹ * Real.exp (-(n : ℝ) * d^2/8) := by
  obtain ⟨d, hd, hgap⟩ := isolated_fibre (lawOf μ X) q hfin
  let r := d^2 / 16
  have hr : 0 < r := by dsimp [r]; positivity
  have hm' := measureReal_mono (μ := π) (fibre_subset_klBall (lawOf μ X) q hr.le)
  refine ⟨d, hd, ?_⟩
  filter_upwards [exponential_posterior_ae X hmeas hind hid q laws hm hd hr (mass.trans_le hm')] with ω hω
  rw [hgap] at hω
  filter_upwards [hω] with n hn
  intro S hS
  apply (event_error π (lawOf μ X) q laws hm X ω n hn.1 mass S hS).trans
  apply hn.2.trans
  rw [show -(n:ℝ)*d^2/4 + 2*n*r = -(n:ℝ)*d^2/8 by dsimp [r]; ring]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ mass hm') (Real.exp_pos _).le

/-- Two equally likely labels, one possible observation, and no identifying
information: the posterior of either label stays one half for every n. -/
theorem duplicate_labels (b : Bool) (n : ℕ) :
    posterior (PMF.uniformOfFintype Bool).toMeasure
      (fun (_ : Bool) (_ : Unit) => (1 : ℝ))
      (fun (_ : ℕ) (_ : Unit) => ()) () n {b} = 1 / 2 := by
  unfold posterior
  simp only [likelihood, Finset.prod_const_one, integral_const, probReal_univ, smul_eq_mul, mul_one, div_one]
  rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num

#print axioms measurableSet_fibre
#print axioms isolated_fibre
#print axioms fibre_subset_klBall
#print axioms supports_klBall
#print axioms within_fibre
#print axioms event_error
#print axioms exact_event_error
#print axioms finite_image_posterior_ae
#print axioms finite_image_exponential_ae
#print axioms duplicate_labels

end
end Foundation.PosteriorFibre
