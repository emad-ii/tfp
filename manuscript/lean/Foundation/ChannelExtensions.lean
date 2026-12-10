import Foundation.ChannelBayes
import Foundation.ExactUnderdetermination
import Foundation.MURootAudit
import Foundation.Determination
import Mathlib

/-! # Channel, chance and observational equivalence
Each result states the information needed for its own question; calibration,
stochastic laws, and an admissible observation are not inferred from MU. -/
namespace Foundation.ChannelExtensions
open MeasureTheory ProbabilityTheory Information ChannelBayes
open scoped BigOperators ProbabilityTheory

/-! ## Posterior laws and calibration (§16) -/

/-- §§16.2, 16.1. A hidden state may be a joint world/channel parameter.
After a supported calibration signal, integrating the prediction kernels against
the updated joint law gives a normalized predictive channel, determined by
the same joint weights as Bayes' rule. -/
theorem learned_predictive {H S T : Type} [Fintype H] [Fintype S] [Fintype T]
    {p : H → ℝ} {K : H → S → ℝ} (hp : IsLaw p) (hK : ∀ h, IsLaw (K h))
    (s : S) (hs : 0 < push p K s) (predict : H → T → ℝ)
    (hpred : ∀ h, IsLaw (predict h)) :
    IsLaw (push (posterior p K s) predict) ∧
    ∀ t, push (posterior p K s) predict t =
      (∑ h, p h * K h s * predict h t) / push p K s := by
  refine ⟨push_law (finite_channel_update hp hK s hs).1 hpred, fun t => ?_⟩
  simp only [push, ChannelBayes.posterior, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- §16.2. On a standard Borel hidden space, the posterior over the
joint world/parameter state is characterized up to predictive null sets.
Prediction integrates its state-specific channel. S may be the entire
calibration dataset, not a single binary outcome. -/
theorem learned_channel {U S T : Type*} [MeasurableSpace U] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace U] [Nonempty U]
    (π : Measure U) [IsProbabilityMeasure π] (K : Kernel U S) [IsMarkovKernel K]
    (predict : Kernel U T) [IsMarkovKernel predict] :
    (K ∘ₘ π) ⊗ₘ (K†π) = (π ⊗ₘ K).map Prod.swap ∧
    (∀ (Q : Kernel S U) [IsMarkovKernel Q],
      (K ∘ₘ π) ⊗ₘ Q = (π ⊗ₘ K).map Prod.swap → Q =ᵐ[K ∘ₘ π] K†π) ∧
    IsMarkovKernel (predict ∘ₖ K†π) ∧
    ∀ s B, MeasurableSet B → (predict ∘ₖ K†π) s B = ∫⁻ u, predict u B ∂(K†π) s :=
  ⟨compProd_posterior_eq_map_swap, fun _ _ h => ae_eq_posterior_of_compProd_eq h,
    inferInstance, fun s _ hB => Kernel.comp_apply' _ _ s hB⟩

/-- §§16.3, 22.1. Reliability is identifiable exactly when it factors
through the actual observable law (including any supplied anchors). -/
theorem calibration_factors {H O : Type} (signal : H → O) (accuracy : H → ℝ) :
    (∀ x y, signal x = signal y → accuracy x = accuracy y) ↔
    ∃! a : Set.range signal → ℝ, ∀ x, a ⟨signal x, x, rfl⟩ = accuracy x := by
  constructor
  · intro h
    let a : Set.range signal → ℝ := fun y => accuracy (Classical.choose y.property)
    have ha (x : H) : a ⟨signal x, x, rfl⟩ = accuracy x :=
      h _ _ (Classical.choose_spec (show signal x ∈ Set.range signal from ⟨x, rfl⟩))
    refine ⟨a, ha, fun b hb => ?_⟩
    funext y
    obtain ⟨y, x, rfl⟩ := y
    exact (hb x).trans (ha x).symm
  · rintro ⟨a, ha, _⟩ x y h
    rw [← ha x, ← ha y]
    congr 1
    exact Subtype.ext h

/-- §§16.3 and 22.1: label swapping retains the observable probability at
every prevalence, not just the balanced prevalence. -/
theorem swap_truth_labels (q r : ℝ) :
    q*r+(1-q)*(1-r) = (1-q)*(1-r)+(1-(1-q))*(1-(1-r)) := by ring

/-- §16.4. With the intermediate state specified, the effective channel
integrates the next conditional kernel over that state. Associativity
makes this compositional at every chain length. -/
theorem channel_chain {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T] (K : Kernel X Y) (L : Kernel Y Z)
    (M : Kernel Z T) :
    (∀ x B, MeasurableSet B → (L ∘ₖ K) x B = ∫⁻ y, L y B ∂K x) ∧
    M ∘ₖ (L ∘ₖ K) = (M ∘ₖ L) ∘ₖ K :=
  ⟨fun x _ hb => Kernel.comp_apply' _ _ x hb, (Kernel.comp_assoc _ _ _).symm⟩

/-- §16.4. Path fidelity means *all stages* are error-free; agreement
only at the ends may also count cancellations and is a different event. -/
theorem independent_path {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {good : I → Set Ω} (ind : iIndepSet good μ) (t : Finset I) :
    μ (⋂ i ∈ t, good i) = ∏ i ∈ t, μ (good i) := ind.meas_biInter t

/-- §§16.5, 19.5, 21.2: one factor controls all three alternatives;
a report's interpretation is not fixed by its token. -/
theorem report_change (p a b : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hz : 0 < p*a+(1-p)*b) :
    (p < p*a/(p*a+(1-p)*b) ↔ b < a) ∧
    (p*a/(p*a+(1-p)*b) = p ↔ a = b) ∧
    (p*a/(p*a+(1-p)*b) < p ↔ a < b) := by
  have factor : p*a-p*(p*a+(1-p)*b) = p*(1-p)*(a-b) := by ring
  have h : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  refine ⟨ExactUnderdetermination.confirmation_iff_likelihood_order p a b hp hp' hz, ?_, ?_⟩
  · rw [div_eq_iff hz.ne', ← sub_eq_zero, factor, mul_eq_zero, or_iff_right h.ne', sub_eq_zero]
  · rw [div_lt_iff₀ hz, ← sub_neg, factor, mul_neg_iff]
    simp [h, h.not_gt]

/-- §16.6. Internal licensing propagates by composing consequence steps. -/
theorem consequence_transmission {P : Type*} {entails : P → P → Prop}
    (compose : ∀ {x y z}, entails x y → entails y z → entails x z) {b p q : P} (bp : entails b p) (pq : entails p q) :
    entails b q := compose bp pq

/-- §16.7. Holding an observation token fixed, support of an already
known route removes the old alternative set. On enlargement only the
new alternatives can destroy discrimination. -/
theorem expanded_alternatives {W S : Type*} (trace : W → S) (actual : W)
    (old new : Set W) (sound : ∀ w ∈ old, trace w ≠ trace actual) :
    (∀ w ∈ old ∪ new, trace w ≠ trace actual) ↔
      ∀ w ∈ new \ old, trace w ≠ trace actual := by
  constructor
  · exact fun h w hw => h w (.inr hw.1)
  · rintro h w (ho|hn)
    · exact sound w ho
    · by_cases ho : w ∈ old
      · exact sound w ho
      · exact h w ⟨hn,ho⟩

/-- §16.7. At fixed background, an entailment cannot introduce a false
positive. The same accepted signals may fail on newly relevant worlds;
checking precisely those worlds is necessary and sufficient. 'accept'
is whichever signal/support/threshold test the route already specifies. -/
theorem route_domain_change {W : Type*} (P Q accept : W → Prop) (old new : Set W)
    (entails : ∀ w, P w → Q w)
    (sound : ∀ w ∈ old, accept w → P w) :
    (∀ w ∈ old, accept w → Q w) ∧
    ((∀ w ∈ old ∪ new, accept w → Q w) ↔
      ∀ w ∈ new \ old, accept w → Q w) := by
  have prior : ∀ w ∈ old, accept w → Q w := fun w hw ha => entails w (sound w hw ha)
  refine ⟨prior, fun h w hw => h w (.inr hw.1), ?_⟩
  rintro h w (ho|hn)
  · exact prior w ho
  · by_cases ho : w ∈ old
    · exact prior w ho
    · exact h w ⟨hn,ho⟩

/-! ## Evidence, prices and chance (§§19–20) -/

/-- §§19.5, 21.2. A single signal interpreted under three bona fide
binary channels: respectively confirming, neutral, or disconfirming for
every nondegenerate prior. -/
theorem three_channels (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let update (a b : ℝ) := p*a/(p*a+(1-p)*b)
    let models : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
    (∃ ab ∈ models, p < update ab.1 ab.2) ∧
    (∃ ab ∈ models, p = update ab.1 ab.2) ∧
    (∃ ab ∈ models, update ab.1 ab.2 < p) := by
  dsimp only
  refine ⟨⟨(1,0), by norm_num [Set.mem_prod,Set.mem_Icc], ?_⟩,
    ⟨(1,1), by norm_num [Set.mem_prod,Set.mem_Icc], ?_⟩,
    ⟨(0,1), by norm_num [Set.mem_prod,Set.mem_Icc], ?_⟩⟩
  · simpa [hp.ne'] using hp'
  · simp
  · simpa using hp

/-- §20.1. All compatible reference classes are retained. Their range
gives the unique sound, exhaustive numerical report; distinct class
values exclude any justified point. -/
theorem reference_class_family {I : Type*} (val : I → ℝ) (R : Set ℝ) :
    ((∀ i, val i ∈ R) ∧ (∀ a ∈ R, ∃ i, val i = a)) ↔ R = Set.range val := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Set.Subset.antisymm h₂ (by rintro a ⟨i,rfl⟩; exact h₁ i)
  · rintro rfl; exact ⟨fun i => ⟨i,rfl⟩, fun _ h => h⟩

/-- §20.2. A two-outcome lottery suffices: it even keeps the excluded
outcome strictly possible. No rule equates large probability with entailment. -/
theorem lottery {p : ℝ} (hp : p < 1) :
    ∃ w : Bool → ℝ, IsLaw w ∧ p < w false ∧ 0 < w true := by
  let a := (max p 0+1)/2
  have u : max p 0 < 1 := max_lt hp (by norm_num)
  refine ⟨fun b => if b then 1-a else a, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro b; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      dsimp [a] <;> linarith [le_max_right p 0]
  · simp
  · change p < a
    dsimp [a]; linarith [le_max_left p 0]
  · change 0 < 1-a
    dsimp [a]; linarith

/-- §20.3. Buy a partition for less than one, or short it for more than
one. The portfolio is a signed quantity of each ticket, not a bound on
an abstract score. -/
theorem dutch_partition {I : Type*} [Fintype I] [DecidableEq I] (price : I → ℝ)
    (bad : ∑ i, price i ≠ 1) :
    ∃ quantity : I → ℝ, ∀ state : I,
      0 < ∑ i, quantity i * ((if state = i then 1 else 0) - price i) := by
  rcases lt_or_gt_of_ne bad with h | h
  · refine ⟨fun _ => 1, fun s => ?_⟩
    simpa [Finset.sum_sub_distrib] using sub_pos.mpr h
  · refine ⟨fun _ => -1, fun s => ?_⟩
    simpa [neg_sub, Finset.sum_sub_distrib] using sub_pos.mpr h

/-- §20.3. Arbitrage between replicating portfolios gives the additivity
case (disjoint ticket indicators add pointwise). -/
theorem dutch_replication {Ω : Type*} {X Y : Ω → ℝ} (equalPay : ∀ w, X w = Y w)
    {p q : ℝ} (bad : p ≠ q) :
    ∃ sign ∈ ({-1, 1} : Set ℝ), ∀ w, 0 < sign * ((X w-p)-(Y w-q)) := by
  rcases lt_or_gt_of_ne bad with h | h
  · exact ⟨1, by simp, fun w => by rw [equalPay]; linarith⟩
  · exact ⟨-1, by simp, fun w => by rw [equalPay]; linarith⟩

/-- §20.3. Going long a negative-priced claim or short an overpriced one
is a sure gain whenever its pointwise payoff lies in [0,1]. -/
theorem dutch_improper {Ω : Type*} (X : Ω → ℝ) (bounds : ∀ w, X w ∈ Set.Icc 0 1)
    {p : ℝ} (bad : p < 0 ∨ 1 < p) :
    ∃ sign ∈ ({-1, 1} : Set ℝ), ∀ w, 0 < sign*(X w-p) := by
  rcases bad with h | h
  · exact ⟨1, by simp, fun w => by linarith [(bounds w).1]⟩
  · exact ⟨-1, by simp, fun w => by linarith [(bounds w).2]⟩

/-- Ordinary real-valued conditional probability on a non-null event.
The definition agrees with the library's conditional measure. -/
noncomputable def eventConditional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) : ℝ := μ.real (B ∩ A) / μ.real B

theorem eventConditional_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) (hB : MeasurableSet B) :
    eventConditional μ A B = (μ[A | B]).toReal := by
  rw [cond_apply hB]
  simp [eventConditional,measureReal_def,div_eq_inv_mul]

/-- Adding a binary observation does not refine a measurable set any
further *within* either of that observation's two cells. -/
private theorem binary_trace {Ω : Type*} (m : MeasurableSpace Ω)
    (E D S : Set Ω) (hd : (Subtype.val : D → Ω) ⁻¹' E = Set.univ ∨
      (Subtype.val : D → Ω) ⁻¹' E = ∅)
    (hs : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {E}] S) :
    ∃ B, MeasurableSet[m] B ∧ S ∩ D = B ∩ D := by
  have ht : MeasurableSet[(m ⊔ MeasurableSpace.generateFrom {E}).comap
      (Subtype.val : D → Ω)] ((Subtype.val : D → Ω) ⁻¹' S) := ⟨S,hs,rfl⟩
  have heq : (m ⊔ MeasurableSpace.generateFrom {E}).comap (Subtype.val : D → Ω) =
      m.comap (Subtype.val : D → Ω) := by
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_generateFrom, Set.image_singleton]
    rcases hd with hd|hd
    · rw [hd,MeasurableSpace.generateFrom_singleton_univ,sup_bot_eq]
    · rw [hd,MeasurableSpace.generateFrom_singleton_empty,sup_bot_eq]
  rw [heq] at ht
  obtain ⟨B,hB,h⟩ := ht
  refine ⟨B,hB,Set.ext fun x => ?_⟩
  by_cases hx : x ∈ D
  · have hh := Set.ext_iff.1 h ⟨x,hx⟩
    change x ∈ B ↔ x ∈ S at hh
    simp [hx, hh]
  · simp [hx]

/-- §20.4. Calibration survives a conditionally independent binary
observation. Conditional independence has its conventional, noncircular
kernel definition. The proof checks equality of set integrals; the two
cells of the additional observation exhaust the enlarged sigma algebra. -/
theorem calibrated_admissible {Ω : Type*} {m : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m) {C : Ω → ℝ}
    (hc : Measurable[m₀] C) (bounds : ∀ᵐ w ∂μ, C w ∈ Set.Icc 0 1)
    {H E : Set Ω} (hH : MeasurableSet[m] H) (hE : MeasurableSet[m] E)
    (calibrated : μ⟦H | m₀⟧ =ᵐ[μ] C) (ind : CondIndepSet m₀ hm H E μ) :
    μ⟦H | m₀ ⊔ MeasurableSpace.generateFrom {E}⟧ =ᵐ[μ] C := by
  let F := H.indicator (1 : Ω → ℝ)
  let G := E.indicator (1 : Ω → ℝ)
  have hFi : Integrable F μ := (integrable_const 1).indicator hH
  have hGi : Integrable G μ := (integrable_const 1).indicator hE
  have cbd : ∀ᵐ w ∂μ, ‖C w‖ ≤ 1 := bounds.mono fun w hw => by
    simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2
  have hCi : Integrable C μ := Integrable.of_bound (hc.mono hm le_rfl).aestronglyMeasurable 1 cbd
  have hCG : Integrable (C * G) μ := hGi.bdd_mul (hc.mono hm le_rfl).aestronglyMeasurable cbd
  have hFG : Integrable ((H ∩ E).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator (hH.inter hE)
  have eqCE : μ[(H ∩ E).indicator (1 : Ω → ℝ) | m₀] =ᵐ[μ] μ[C*G | m₀] := by
    have ci := (condIndepSet_iff m₀ hm H E hH hE μ).mp ind
    exact ci.trans ((calibrated.mul (.refl _ _)).trans
      (condExp_stronglyMeasurable_mul_of_bound hm hc.stronglyMeasurable hGi 1 cbd).symm)
  have total (B : Set Ω) (hb : MeasurableSet[m₀] B) :
      ∫ w in B, F w ∂μ = ∫ w in B, C w ∂μ := by
    rw [← setIntegral_condExp hm hFi hb]
    exact integral_congr_ae (ae_restrict_of_ae calibrated)
  have onE (B : Set Ω) (hb : MeasurableSet[m₀] B) :
      ∫ w in B ∩ E, F w ∂μ = ∫ w in B ∩ E, C w ∂μ := by
    have eqI := integral_congr_ae (ae_restrict_of_ae (s := B) eqCE)
    rw [setIntegral_condExp hm hFG hb, setIntegral_condExp hm hCG hb] at eqI
    have e1 : (H ∩ E).indicator (1 : Ω → ℝ) = E.indicator F := by
      ext w; by_cases he : w ∈ E <;> by_cases hh : w ∈ H <;> simp [F,he,hh]
    have e2 : C*G = E.indicator C := by
      ext w; by_cases he : w ∈ E <;> simp [G,he]
    rwa [e1,e2,setIntegral_indicator hE,setIntegral_indicator hE] at eqI
  have onEc (B : Set Ω) (hb : MeasurableSet[m₀] B) :
      ∫ w in B ∩ Eᶜ, F w ∂μ = ∫ w in B ∩ Eᶜ, C w ∂μ := by
    have hd : B ∩ Eᶜ = B \ (B ∩ E) := by ext; simp
    rw [hd,setIntegral_sdiff ((hm _ hb).inter hE) hFi.integrableOn Set.inter_subset_left,
      setIntegral_sdiff ((hm _ hb).inter hE) hCi.integrableOn Set.inter_subset_left,total B hb,onE B hb]
  have hs : m₀ ⊔ MeasurableSpace.generateFrom {E} ≤ m :=
    sup_le hm (MeasurableSpace.generateFrom_le (by simpa using hE))
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hs hFi (fun _ _ _ => hCi.integrableOn) _
    (StronglyMeasurable.aestronglyMeasurable ((hc.mono (show m₀ ≤ m₀ ⊔ MeasurableSpace.generateFrom {E} from le_sup_left) le_rfl).stronglyMeasurable))
  intro S hS _
  obtain ⟨B,hB,hBE⟩ := binary_trace m₀ E E S (.inl (by ext; simp)) hS
  obtain ⟨D,hD,hDE⟩ := binary_trace m₀ E Eᶜ S (.inr (by ext; simp)) hS
  have hdis : Disjoint (S ∩ E) (S ∩ Eᶜ) := Set.disjoint_left.2 fun _ a b => b.2 a.2
  have hun : S = (S ∩ E) ∪ (S ∩ Eᶜ) := by ext; simp
  change ∫ w in S, C w ∂μ = ∫ w in S, F w ∂μ
  rw [hun,setIntegral_union hdis ((hs _ hS).inter hE.compl) hCi.integrableOn hCi.integrableOn,
    setIntegral_union hdis ((hs _ hS).inter hE.compl) hFi.integrableOn hFi.integrableOn,
    hBE,hDE,onE B hB,onEc D hD]

/-- §20.4, pointwise statement on any positive atom where the reported
chance is constant. The arbitrary prior sigma algebra may in particular
be the one generated by C. -/
theorem calibrated_atom {Ω : Type*} {m : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m) {C : Ω → ℝ}
    (hc : Measurable[m₀] C) (bounds : ∀ᵐ w ∂μ, C w ∈ Set.Icc 0 1)
    {H E : Set Ω} (hH : MeasurableSet[m] H) (hE : MeasurableSet[m] E)
    (cal : μ⟦H | m₀⟧ =ᵐ[μ] C) (ind : CondIndepSet m₀ hm H E μ)
    (q : ℝ) (mass : μ.real (C ⁻¹' {q} ∩ E) ≠ 0) :
    @eventConditional Ω m μ H (C ⁻¹' {q} ∩ E) = q := by
  let T := C ⁻¹' {q} ∩ E
  let J := m₀ ⊔ MeasurableSpace.generateFrom {E}
  have hJ : J ≤ m := sup_le hm (MeasurableSpace.generateFrom_le (by simpa using hE))
  have hle₀ : m₀ ≤ J := le_sup_left
  have hleE : MeasurableSpace.generateFrom {E} ≤ J := le_sup_right
  have ht : MeasurableSet[J] T :=
    (hle₀ _ (hc (measurableSet_singleton q))).inter
      (hleE E (MeasurableSpace.measurableSet_generateFrom (by simp)))
  have h := calibrated_admissible hm hc bounds hH hE cal ind
  have hh : μ.real (T ∩ H) = μ.real T * q := calc
    _ = ∫ w in T, H.indicator (1 : Ω → ℝ) w ∂μ := by
      rw [setIntegral_indicator hH]; simp
    _ = ∫ w in T, (μ⟦H | J⟧) w ∂μ :=
      (setIntegral_condExp hJ ((integrable_const 1).indicator hH) ht).symm
    _ = ∫ w in T, C w ∂μ := integral_congr_ae (ae_restrict_of_ae h)
    _ = ∫ _ in T, q ∂μ := setIntegral_congr_fun (hJ _ ht) fun _ hw => hw.1
    _ = _ := by simp
  exact (div_eq_iff mass).2 (hh.trans (mul_comm _ _))

/-- §20.5. The reported posterior is calibrated on its own generated
sigma algebra, by the tower property. -/
theorem reflection {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m)
    (f : Ω → ℝ) :
    let Q := μ[f | m₀]
    μ[f | MeasurableSpace.comap Q inferInstance] =ᵐ[μ] Q := by
  let Q := μ[f | m₀]
  let mQ := MeasurableSpace.comap Q inferInstance
  have hQ : Measurable[m₀] Q := stronglyMeasurable_condExp.measurable
  have hle : mQ ≤ m₀ := hQ.comap_le
  have hQQ : Measurable[mQ] Q := Measurable.of_comap_le le_rfl
  have tower := (condExp_condExp_of_le (μ := μ) (f := f) hle hm).symm
  rwa [condExp_of_stronglyMeasurable (hle.trans hm) hQQ.stronglyMeasurable integrable_condExp] at tower

/-- §20.5. A positive-probability level set has conditional mean q.
For an event indicator this is the conditional event probability. -/
theorem reflection_atom {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m)
    {f : Ω → ℝ} (hf : Integrable f μ) (q : ℝ) :
    let Q := μ[f | m₀]
    let E := Q ⁻¹' {q}
    μ.real E ≠ 0 → (∫ w in E, f w ∂μ)/μ.real E = q := by
  let Q := μ[f | m₀]
  let E := Q ⁻¹' {q}
  have hs : MeasurableSet[m₀] E := stronglyMeasurable_condExp.measurable (measurableSet_singleton q)
  change μ.real E ≠ 0 → (∫ w in E, f w ∂μ) / μ.real E = q
  intro mass
  apply (div_eq_iff mass).2
  calc
    _ = ∫ w in E, Q w ∂μ := (setIntegral_condExp hm hf hs).symm
    _ = ∫ _ in E, q ∂μ := setIntegral_congr_fun (hm _ hs) fun _ hw => hw
    _ = _ := by simp [mul_comm]

/-- §20.6. After an empirical refinement preserving a consistent premise,
the same fixed reflexive consequence relation still has its MU witness. -/
theorem mu_survives_refinement {P : Type*} {C E : P → Prop} (V : P → P → Prop)
    (refl : ∀ p, V p p) (survives : ∃ p, C p ∧ E p) :
    MU (fun p => C p ∧ E p) V ∧ MU C V :=
  ⟨mu_of_reflexive _ _ refl survives,
    mu_of_reflexive _ _ refl (survives.imp fun _ h => h.1)⟩

/-! ## Conditioning and representation (§§21–22) -/

/-- §§21.4 and 22.2. Both hypotheses are measured under the same current
background. Only the new relation/report contributes a fresh likelihood. -/
theorem posterior_odds {p p' a b z : ℝ}
    (hp' : p' ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) :
    (p*a/z)/(p'*b/z) = (a/b)*(p/p') := by field_simp

/-- §22.2. The peer report updates the current, already conditioned
measure. The two compared hypotheses need not even exhaust the space. -/
theorem event_odds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B M : Set Ω} (ha : μ.real A ≠ 0) (hb : μ.real B ≠ 0)
    (hm : μ.real M ≠ 0) (hbM : μ.real (B ∩ M) ≠ 0) :
    eventConditional μ A M / eventConditional μ B M =
      eventConditional μ M A / eventConditional μ M B * (μ.real A / μ.real B) := by
  simp only [eventConditional, Set.inter_comm M]
  field_simp

/-- §21.4. Old evidence of probability one contributes no second
likelihood. It can be retained explicitly inside the conditioning events. -/
theorem old_evidence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B M E : Set Ω} (hE : MeasurableSet E) (old : μ E = 1)
    (ha : μ.real A ≠ 0) (hb : μ.real B ≠ 0) (hm : μ.real M ≠ 0)
    (hbM : μ.real (B ∩ M) ≠ 0) :
    eventConditional μ A M / eventConditional μ B M =
      eventConditional μ M (A ∩ E) / eventConditional μ M (B ∩ E) *
        (μ.real A / μ.real B) := by
  have aeE : ∀ᵐ w ∂μ, w ∈ E := (mem_ae_iff_prob_eq_one hE).2 old
  have erase (D : Set Ω) : D ∩ E =ᵐ[μ] D := aeE.mono fun w hw => propext ⟨And.left, fun hd => ⟨hd,hw⟩⟩
  have eqc (D : Set Ω) : eventConditional μ M (D ∩ E) = eventConditional μ M D := by
    unfold eventConditional
    rw [measureReal_congr (ae_eq_set_inter (erase D) (.rfl)), measureReal_congr (erase D)]
  rw [eqc, eqc]
  exact event_odds ha hb hm hbM

/-- §21.5. Under an explicit code-length ordering, a representation
uniquely selects a hypothesis if and only if the minimum is strict.
Equal best descriptions do not acquire a tie-breaker by calling the
score a complexity measure. -/
theorem strict_selection_iff {H : Type*} {A : Set H} (score : H → ℝ) (h : H) :
    {x ∈ A | ∀ y ∈ A, score x ≤ score y} = {h} ↔
    h ∈ A ∧ ∀ x ∈ A, x ≠ h → score h < score x := by
  constructor
  · intro eq
    have hh : h ∈ {x ∈ A | ∀ y ∈ A, score x ≤ score y} := eq ▸ Set.mem_singleton h
    refine ⟨hh.1, fun x hx hne => lt_of_le_of_ne (hh.2 x hx) (fun e => hne ?_)⟩
    have hhx : x ∈ {z ∈ A | ∀ y ∈ A, score z ≤ score y} :=
      ⟨hx,fun y hy => e.symm ▸ hh.2 y hy⟩
    rw [eq] at hhx
    exact hhx
  · rintro ⟨hh, strict⟩
    ext x
    constructor
    · intro hmin
      by_contra ne
      exact (strict x hmin.1 ne).not_ge (hmin.2 h hh)
    · intro hx
      have hx' : x = h := hx
      subst x
      refine ⟨hh,fun y hy => ?_⟩
      rcases eq_or_ne y h with rfl|hn
      · rfl
      · exact (strict y hy hn).le

/-- §21.5. Two representation languages can rank the exact same
compatible continuations in opposite order; if the representation
has not been supplied, neither continuation is uniquely shortest. -/
theorem reversal_of_language :
    let length (r h : Bool) : ℝ := if h = r then 1 else 2
    ∀ r : Bool, {h : Bool | ∀ k : Bool, length r h ≤ length r k} = {r} := by
  intro length r
  ext h
  by_cases same : h = r
  · subst h
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,iff_true]
    intro k
    by_cases hk : k = r <;> simp [length,hk]
  · simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,same,iff_false,not_forall,not_le]
    exact ⟨r, by simp [length,same]⟩

/-! ## Common knowledge and causal direction (§§27–28) -/

/-- §27.1. A common-knowledge component is an event measurable to each
agent. If their posterior values are known throughout that component, both
equal the conditional mean on it. This covers general probability spaces
and allows null exceptional sets; no finite partition is required. -/
theorem measurable_common_knowledge_agreement {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m) {f : Ω → ℝ} (hf : Integrable f μ)
    {E : Set Ω} (h₁ : MeasurableSet[m₁] E) (h₂ : MeasurableSet[m₂] E)
    (positive : μ.real E ≠ 0) {a b : ℝ}
    (ha : μ[f | m₁] =ᵐ[μ.restrict E] fun _ => a)
    (hb : μ[f | m₂] =ᵐ[μ.restrict E] fun _ => b) : a = b := by
  have mass_eq (mi : MeasurableSpace Ω) (hmi : mi ≤ m) (hE : MeasurableSet[mi] E)
      (v : ℝ) (hv : μ[f | mi] =ᵐ[μ.restrict E] fun _ => v) :
      ∫ w in E, f w ∂μ = μ.real E * v := by
    rw [← setIntegral_condExp hmi hf hE, integral_congr_ae hv]
    simp
  exact mul_left_cancel₀ positive ((mass_eq _ hm₁ h₁ a ha).symm.trans (mass_eq _ hm₂ h₂ b hb))

/-- §28.1. The residual is the second component of a linear image of a
jointly Gaussian pair. Its covariance with the first component vanishes
at exactly the regression coefficient, giving independence. -/
theorem gaussian_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : HasGaussianLaw (fun w => (X w,Y w)) P)
    (hv : Var[X; P] ≠ 0) :
    let a := cov[X, Y; P] / Var[X; P]
    HasGaussianLaw (fun w => Y w - a*X w) P ∧
    IndepFun X (fun w => Y w - a*X w) P ∧
    ∀ w, Y w = a*X w + (Y w - a*X w) := by
  have := h.isProbabilityMeasure
  intro a
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  have joint : HasGaussianLaw (fun w => (X w, Y w - a*X w)) P :=
    h.map (F.prod (G - a • F))
  have hx := h.fst.memLp_two
  have hy := h.snd.memLp_two
  refine ⟨joint.snd, joint.indepFun_of_covariance_eq_zero ?_, fun w => by ring⟩
  rw [covariance_fun_sub_right hx hy (hx.const_mul a), covariance_const_mul_right,
    covariance_self h.fst.aemeasurable]
  dsimp [a]
  field_simp
  ring

/-- §28.1. Both regressions hold for the very same jointly Gaussian variables;
no second observational law, interventions, or orienting assumption is used. -/
theorem two_gaussian_orientations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : HasGaussianLaw (fun w => (X w,Y w)) P)
    (hx : Var[X; P] ≠ 0) (hy : Var[Y; P] ≠ 0) :
    (∃ a e, HasGaussianLaw e P ∧ IndepFun X e P ∧ ∀ w, Y w = a*X w + e w) ∧
    (∃ b e, HasGaussianLaw e P ∧ IndepFun Y e P ∧ ∀ w, X w = b*Y w + e w) := by
  have rev : HasGaussianLaw (fun w => (Y w,X w)) P :=
    h.map ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
  exact ⟨⟨_, _, gaussian_residual h hx⟩, ⟨_, _, gaussian_residual rev hy⟩⟩

/-! ## Kernel dependency audit -/

#print axioms learned_predictive
#print axioms learned_channel
#print axioms calibration_factors
#print axioms swap_truth_labels
#print axioms channel_chain
#print axioms independent_path
#print axioms report_change
#print axioms consequence_transmission
#print axioms expanded_alternatives
#print axioms route_domain_change
#print axioms three_channels
#print axioms reference_class_family
#print axioms lottery
#print axioms dutch_partition
#print axioms dutch_replication
#print axioms dutch_improper
#print axioms eventConditional_eq
#print axioms calibrated_admissible
#print axioms calibrated_atom
#print axioms reflection
#print axioms reflection_atom
#print axioms mu_survives_refinement
#print axioms posterior_odds
#print axioms event_odds
#print axioms old_evidence
#print axioms strict_selection_iff
#print axioms reversal_of_language
#print axioms measurable_common_knowledge_agreement
#print axioms gaussian_residual
#print axioms two_gaussian_orientations
#print axioms MeasureTheory.martingale_condExp

end Foundation.ChannelExtensions
