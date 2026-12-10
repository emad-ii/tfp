import Foundation.GeneralProjection

/-! # Strict uniqueness of an attained finite-cost relative-entropy projection
The midpoint test works on arbitrary measurable spaces. It neither assumes a
positive density nor invokes topological compactness or a multiplier. -/

noncomputable section
open MeasureTheory InformationTheory Filter
open scoped ENNReal
namespace Foundation.StrictProjection

variable {X : Type*} [MeasurableSpace X]

private def avg (a b : ℝ) := (a+b)/2
private def phi (t : ℝ) := t * Real.log t

private theorem half_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x/2)*Real.log x - (x/2)*Real.log 2 ≤ (x/2)*Real.log (avg x y) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  · have hle : x/2 ≤ avg x y := by unfold avg; linarith
    have hh := Real.log_le_log (by positivity : 0 < x/2) hle
    rw [Real.log_div h.ne' (by norm_num : (2:ℝ) ≠ 0)] at hh
    have hmul := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x/2)
    linarith

private theorem mid_log_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    avg (phi x) (phi y) - avg x y * Real.log 2 ≤ phi (avg x y) := by
  have h1 := half_log hx hy
  have h2 := half_log hy hx
  rw [show avg y x = avg x y by simp only [avg, add_comm]] at h2
  dsimp [avg, phi] at *
  linarith only [h1,h2]

private theorem mid_log_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    phi (avg x y) < avg (phi x) (phi y) := by
  have h := Real.strictConvexOn_mul_log.2 (show x ∈ Set.Ici (0:ℝ) from hx)
    (show y ∈ Set.Ici (0:ℝ) from hy) hne (by norm_num : 0 < (1/2:ℝ))
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  simp only [smul_eq_mul] at h
  rwa [show (1/2:ℝ)*x + (1/2:ℝ)*y = avg x y by unfold avg; ring,
    show (1/2:ℝ)*(x*Real.log x) + (1/2:ℝ)*(y*Real.log y) = avg (phi x) (phi y) by unfold avg phi; ring] at h

private theorem mid_log_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi (avg x y) ≤ avg (phi x) (phi y) := by
  by_cases he : x=y
  · subst y
    simp [avg]
  · exact (mid_log_strict hx hy he).le

/-- Probability mixtures use nonnegative measure scalars. -/
def mix (P Q : Measure X) : Measure X :=
  ENNReal.ofReal (1/2) • P + ENNReal.ofReal (1/2) • Q

theorem mix_law (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mix P Q) := by
  constructor
  simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ))]
  norm_num

private def reading (P μ : Measure X) (x : X) := (P.rnDeriv μ x).toReal

private theorem reading_mix (P Q μ : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [SigmaFinite μ] : reading (mix P Q) μ =ᵐ[μ] fun x => avg (reading P μ x) (reading Q μ x) := by
  let a := ENNReal.ofReal (1/2)
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (a • P) := ⟨by simp [Measure.smul_apply,ha.lt_top]⟩
  have : IsFiniteMeasure (a • Q) := ⟨by simp [Measure.smul_apply,ha.lt_top]⟩
  filter_upwards [Measure.rnDeriv_add' (a • P) (a • Q) μ,
    Measure.rnDeriv_smul_left_of_ne_top' P μ ha, Measure.rnDeriv_smul_left_of_ne_top' Q μ ha,
    Measure.rnDeriv_lt_top P μ, Measure.rnDeriv_lt_top Q μ] with x hadd hP hQ hfinP hfinQ
  change ((a • P + a • Q).rnDeriv μ x).toReal = _
  rw [hadd]
  change (((a • P).rnDeriv μ x) + ((a • Q).rnDeriv μ x)).toReal = _
  rw [hP,hQ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha hfinP.ne) (ENNReal.mul_ne_top ha hfinQ.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  dsimp only [avg,reading,a]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ))]
  ring

private theorem reading_injective {P Q μ : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ)
    (h : reading P μ =ᵐ[μ] reading Q μ) : P = Q := by
  have hRN : P.rnDeriv μ =ᵐ[μ] Q.rnDeriv μ := by
    filter_upwards [h, Measure.rnDeriv_lt_top P μ, Measure.rnDeriv_lt_top Q μ] with x hx h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' h1.ne h2.ne).mp hx
  rw [← Measure.withDensity_rnDeriv_eq P μ hP, ← Measure.withDensity_rnDeriv_eq Q μ hQ,
    withDensity_congr_ae hRN]

/-- A midpoint of two finite-log-cost laws is in the same domain (for an
infinite reference too). The entropy integral has a strict midpoint gap
whenever the probability measures differ. -/
theorem strict_midpoint {P Q μ : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ)
    (hp : Integrable (llr P μ) P) (hq : Integrable (llr Q μ) Q)
    (hne : P ≠ Q) :
    mix P Q ≪ μ ∧ Integrable (llr (mix P Q) μ) (mix P Q) ∧
    GeneralProjection.entropyCost (mix P Q) μ <
      (GeneralProjection.entropyCost P μ + GeneralProjection.entropyCost Q μ)/2 := by
  let T := mix P Q
  have := mix_law P Q
  have ht : T ≪ μ := (hP.smul_left _).add_left (hQ.smul_left _)
  let p := reading P μ
  let q := reading Q μ
  let m := reading T μ
  let upper (x : X) := avg (phi (p x)) (phi (q x))
  let gap (x : X) := upper x - phi (m x)
  have ha (x : X) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hb (x : X) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hpi : Integrable (fun x => phi (p x)) μ := (integrable_rnDeriv_mul_log_iff hP).mpr hp
  have hqi : Integrable (fun x => phi (q x)) μ := (integrable_rnDeriv_mul_log_iff hQ).mpr hq
  have hup : Integrable upper μ := (hpi.add hqi).div_const _
  have hmi : Integrable m μ := Measure.integrable_toReal_rnDeriv
  have hrel : m =ᵐ[μ] fun x => avg (p x) (q x) := reading_mix P Q μ
  have gMeas : Measurable gap := by
    dsimp [gap,upper,avg,phi,p,q,m,reading]
    fun_prop
  have hgap : ∀ᵐ x ∂μ, 0 ≤ gap x ∧ gap x ≤ m x * Real.log 2 := by
    filter_upwards [hrel] with x hx
    change m x = avg (p x) (q x) at hx
    have hl := mid_log_lower (ha x) (hb x)
    have hu := mid_log_upper (ha x) (hb x)
    simp only [gap, upper, hx]
    exact ⟨sub_nonneg.mpr hu, sub_le_comm.mp hl⟩
  have hgi : Integrable gap μ := Integrable.mono' (hmi.mul_const (Real.log 2))
    gMeas.aestronglyMeasurable (hgap.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)
  have hTf : Integrable (fun x => phi (m x)) μ := by
    convert hup.sub hgi using 1
    funext x
    simp [gap]
  have hTl := (integrable_rnDeriv_mul_log_iff ht).mp hTf
  refine ⟨ht,hTl,?_⟩
  have hgpos : 0 < ∫ x, gap x ∂μ := by
    have hn : 0 ≤ ∫ x, gap x ∂μ := integral_nonneg_of_ae (hgap.mono fun _ h => h.1)
    apply hn.lt_of_ne
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hgap.mono fun _ h => h.1) hgi).mp he.symm
    apply hne
    apply reading_injective hP hQ
    filter_upwards [hz, hrel] with x hz hx
    change p x = q x
    by_contra hne
    have hlt := mid_log_strict (ha x) (hb x) hne
    change m x = avg (p x) (q x) at hx
    change upper x - phi (m x) = 0 at hz
    rw [hx] at hz
    exact hlt.ne (sub_eq_zero.mp hz).symm
  have hg := integral_sub hup hTf
  change (∫ x, gap x ∂μ) = (∫ x, upper x ∂μ) - ∫ x, phi (m x) ∂μ at hg
  have hupper : (∫ x, upper x ∂μ) =
      ((∫ x, phi (p x) ∂μ) + ∫ x, phi (q x) ∂μ)/2 := by
    unfold upper avg
    rw [integral_div, integral_add hpi hqi]
  have eqP : (∫ x, phi (p x) ∂μ) = GeneralProjection.entropyCost P μ := integral_rnDeriv_mul_log hP
  have eqQ : (∫ x, phi (q x) ∂μ) = GeneralProjection.entropyCost Q μ := integral_rnDeriv_mul_log hQ
  have eqT : (∫ x, phi (m x) ∂μ) = GeneralProjection.entropyCost T μ := integral_rnDeriv_mul_log ht
  rw [hupper,eqP,eqQ,eqT] at hg
  linarith

/-- §11.3: an attained finite-cost optimum is unique on every midpoint-closed
admissible family. In particular this holds for convex families. -/
theorem unique_attained_minimizer {μ : Measure X} [SigmaFinite μ] (C : Set (Measure X))
    (hmid : ∀ p ∈ C, ∀ q ∈ C, mix p q ∈ C)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPC : P ∈ C) (hQC : Q ∈ C) (hP : P ≪ μ) (hQ : Q ≪ μ)
    (hp : Integrable (llr P μ) P) (hq : Integrable (llr Q μ) Q)
    (mp : ∀ R ∈ C, IsProbabilityMeasure R → R ≪ μ → Integrable (llr R μ) R →
      GeneralProjection.entropyCost P μ ≤ GeneralProjection.entropyCost R μ)
    (mq : ∀ R ∈ C, IsProbabilityMeasure R → R ≪ μ → Integrable (llr R μ) R →
      GeneralProjection.entropyCost Q μ ≤ GeneralProjection.entropyCost R μ) : P = Q := by
  by_contra hn
  obtain ⟨ha,hi,hm⟩ := strict_midpoint hP hQ hp hq hn
  have ht := hmid P hPC Q hQC
  linarith [mp _ ht (mix_law P Q) ha hi, mq _ ht (mix_law P Q) ha hi]

/-- For finite references the same uniqueness statement uses generalized KL
directly. Normalizing the reference is not required. -/
theorem unique_attained_kl_minimizer {μ : Measure X} [IsFiniteMeasure μ] (C : Set (Measure X))
    (hmid : ∀ p ∈ C, ∀ q ∈ C, mix p q ∈ C)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPC : P ∈ C) (hQC : Q ∈ C) (hp : klDiv P μ ≠ ⊤) (hq : klDiv Q μ ≠ ⊤)
    (mp : ∀ R ∈ C, klDiv P μ ≤ klDiv R μ)
    (mq : ∀ R ∈ C, klDiv Q μ ≤ klDiv R μ) : P = Q := by
  obtain ⟨hP,hPi⟩ := klDiv_ne_top_iff.mp hp
  obtain ⟨hQ,hQi⟩ := klDiv_ne_top_iff.mp hq
  refine unique_attained_minimizer C hmid hPC hQC hP hQ hPi hQi ?_ ?_
  · intro R hRC hprob hR hRi
    have h := ENNReal.toReal_mono (klDiv_ne_top hR hRi) (mp R hRC)
    rw [toReal_klDiv hP hPi, toReal_klDiv hR hRi] at h
    simp only [probReal_univ] at h
    unfold GeneralProjection.entropyCost
    linarith
  · intro R hRC hprob hR hRi
    have h := ENNReal.toReal_mono (klDiv_ne_top hR hRi) (mq R hRC)
    rw [toReal_klDiv hQ hQi, toReal_klDiv hR hRi] at h
    simp only [probReal_univ] at h
    unfold GeneralProjection.entropyCost
    linarith

#print axioms strict_midpoint
#print axioms unique_attained_minimizer
#print axioms unique_attained_kl_minimizer

end Foundation.StrictProjection
