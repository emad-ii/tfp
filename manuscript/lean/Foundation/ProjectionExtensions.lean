import Foundation.AlternationOrder
import Foundation.BranchCostTilt
import Foundation.InformationCharacterization
import Mathlib

/-! # Finite priors and subsequent revisions
All value and cost coordinates, support conditions, and moment constraints in this
file are supplied by the local case. No stochastic or numerical premise is added to MU. -/

noncomputable section
open Foundation.Information
open Filter
open scoped BigOperators Topology
namespace Foundation.ProjectionExtensions

section Complexity
variable {I : Type*} [Fintype I]

/-- Expectation in the specified finite representation. -/
def moment (K q : I → ℝ) : ℝ := ∑ i, q i * K i

/-- Coordinate algebra for all affine cases that follow. -/
theorem moment_mix (K q r : I → ℝ) (a b : ℝ) :
    moment K (a • q + b • r) = a * moment K q + b * moment K r := by
  simp [moment, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem min_le_moment {K q : I → ℝ} {m : ℝ} (hq : IsLaw q) (hm : ∀ i, m ≤ K i) :
    m ≤ moment K q := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hm i) (hq.1 i))
  rwa [← Finset.sum_mul, hq.2, one_mul] at h

theorem minimum_support {K q : I → ℝ} {m : ℝ} (hq : IsLaw q) (hm : ∀ i, m ≤ K i) :
    moment K q ≤ m ↔ ∀ i, m < K i → q i = 0 := by
  have hs : (∑ i, q i * (K i-m)) = moment K q - m := by
    simp only [moment, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
  have hn (i : I) : 0 ≤ q i * (K i-m) := mul_nonneg (hq.1 i) (sub_nonneg.mpr (hm i))
  constructor
  · intro h i hi
    have hle := (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans (hs ▸ sub_nonpos.mpr h)
    exact (mul_eq_zero.mp (le_antisymm hle (hn i))).resolve_right (sub_ne_zero.mpr hi.ne')
  · intro h
    apply sub_nonpos.mp
    rw [← hs]
    exact (Finset.sum_eq_zero fun i _ => by
      rcases (hm i).eq_or_lt with he|he
      · rw [← he, sub_self, mul_zero]
      · rw [h i he, zero_mul]).le

/-- The counting law on a nonempty face, expressed on the ambient alphabet. -/
def uniformFace (S : Finset I) (i : I) : ℝ := by
  classical
  exact if i ∈ S then (S.card : ℝ)⁻¹ else 0

theorem uniformFace_law (S : Finset I) (hS : S.Nonempty) : IsLaw (uniformFace S) := by
  classical
  constructor
  · intro i
    unfold uniformFace
    split <;> positivity
  · have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
    simp [uniformFace, hcard]

/-- Finite counting, including tied minima: support on a given face fixes the
unique entropy maximizer to the uniform law on that face. -/
theorem uniformFace_optimal (S : Finset I) (hS : S.Nonempty) {q : I → ℝ} (hq : IsLaw q)
    (hSdom : ∀ i, i ∉ S → q i = 0) :
    entropy q ≤ entropy (uniformFace S) ∧
      (entropy q = entropy (uniformFace S) ↔ q = uniformFace S) := by
  classical
  let p := uniformFace S
  have hp := uniformFace_law S hS
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hdom : Dominated q p := by
    intro i hi
    have him : i ∈ S := by by_contra no; exact hi (hSdom i no)
    simp [p, uniformFace, him, hn]
  have hform (r : I → ℝ) (hr : IsLaw r) (hrdom : Dominated r p) :
      kl r p = Real.log (S.card : ℝ) - entropy r := by
    rw [kl_eq_log_difference hrdom, Finset.sum_sub_distrib, entropy]
    have hs (i : I) : r i * Real.log (p i) = r i * -(Real.log (S.card : ℝ)) := by
      by_cases hi : i ∈ S
      · simp [p,uniformFace,hi]
      · have hz : r i = 0 := by by_contra hh; exact hrdom i hh (by simp [p,uniformFace,hi])
        simp [hz]
    simp_rw [hs, ← Finset.sum_mul, hr.2, one_mul]
    ring
  have hep : entropy p = Real.log (S.card : ℝ) := by
    have h := hform p hp (fun _ => id)
    rw [kl_self] at h
    linarith
  have hqform := hform q hq hdom
  refine ⟨by linarith [kl_nonneg hq hp hdom], ?_⟩
  constructor
  · intro he
    exact (kl_eq_zero_iff hq hp hdom).mp (by linarith)
  · rintro rfl
    rfl

/-- All three elementary complexity regimes, with the lower and upper cases
coinciding when the complexity coordinate is constant. -/
theorem complexity_extremes [Nonempty I] (K : I → ℝ) (m : ℝ) (hm : ∀ i, m ≤ K i)
    (ha : ∃ i, K i = m) :
    (∀ c, c < m → ¬∃ q, IsLaw q ∧ moment K q ≤ c) ∧
    (∃ q, IsLaw q ∧ moment K q = m ∧ ∀ r, IsLaw r → moment K r ≤ m →
      entropy r ≤ entropy q ∧ (entropy r = entropy q ↔ r = q)) ∧
    (∀ c, moment K (uniform I) ≤ c →
      ∀ r, IsLaw r → entropy r ≤ entropy (uniform I) ∧
        (entropy r = entropy (uniform I) ↔ r = uniform I)) := by
  classical
  let S : Finset I := Finset.univ.filter fun i => K i = m
  obtain ⟨i, hi⟩ := ha
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have qlaw := uniformFace_law _ hS
  refine ⟨?_,⟨uniformFace S, qlaw, ?_, ?_⟩, ?_⟩
  · rintro c hc ⟨q,hq,hqcap⟩
    exact (not_le_of_gt hc) ((min_le_moment hq hm).trans hqcap)
  · apply le_antisymm _ (min_le_moment qlaw hm)
    apply (minimum_support qlaw hm).2
    intro j hj
    simp [uniformFace,S,hj.ne']
  · intro r hr hrcap
    refine uniformFace_optimal S hS hr fun j hj => ?_
    have hne : K j ≠ m := by simpa [S] using hj
    exact (minimum_support hr hm).1 hrcap j ((hm j).lt_of_ne hne.symm)
  · intro _ _ r hr
    have hp : IsLaw (uniform I) := uniform_isLaw
    have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hd : Dominated r (uniform I) := fun _ _ => inv_ne_zero hn
    have he := kl_uniform (q := uniform I) hp
    rw [kl_self] at he
    have h := kl_uniform hr
    refine ⟨by linarith [kl_nonneg hr hp hd], ?_⟩
    constructor
    · intro hh
      exact (kl_eq_zero_iff hr hp hd).mp (by linarith)
    · rintro rfl
      rfl

variable [Nonempty I]

/-- Unit-weight Gibbs distribution; the counting factor cancels. -/
def gibbs (K : I → ℝ) (t : ℝ) : I → ℝ :=
  tilt (fun _ => 1) (fun i => -t * K i)

theorem gibbs_law (K : I → ℝ) (t : ℝ) : IsLaw (gibbs K t) :=
  tilt_law (fun _ => zero_lt_one) _

private theorem gibbs_pos (K : I → ℝ) (t : ℝ) (i : I) : 0 < gibbs K t i :=
  tilt_pos (fun _ => zero_lt_one) _ _

omit [Nonempty I] in
private theorem gibbs_zero (K : I → ℝ) : gibbs K 0 = uniform I := by
  funext i
  simp [gibbs, tilt, partition, uniform]

private theorem log_gibbs (K : I → ℝ) (t : ℝ) (i : I) :
    Real.log (gibbs K t i) =
      -t * K i - Real.log (partition (fun _ => 1) (fun j => -t * K j)) := by
  unfold gibbs tilt
  simp only [one_mul]
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos (fun _ => zero_lt_one) _).ne', Real.log_exp]

/-- The exact entropy-versus-cost identity used in all the interior cases. -/
theorem kl_gibbs (K : I → ℝ) (t : ℝ) {q : I → ℝ} (hq : IsLaw q) :
    kl q (gibbs K t) = t * moment K q +
      Real.log (partition (fun _ => 1) (fun i => -t * K i)) - entropy q := by
  rw [kl_eq_log_difference (fun i _ => (gibbs_pos K t i).ne'), Finset.sum_sub_distrib, entropy]
  simp_rw [log_gibbs, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
  have hfac (i : I) : q i * (-t * K i) = -t * (q i * K i) := by ring
  simp_rw [hfac, ← Finset.mul_sum, moment]
  ring

/-- Strict temperature ordering by symmetric KL. This avoids differentiating
a quotient or assuming the variance formula, and sees exactly the constant-cost exception. -/
theorem gibbs_mean_strictAnti (K : I → ℝ) {i j : I} (hij : K i ≠ K j) :
    StrictAnti (fun t => moment K (gibbs K t)) := by
  intro a b hab
  let p := gibbs K a
  let q := gibbs K b
  have hp := gibbs_law K a
  have hq := gibbs_law K b
  have hd : Dominated p q := fun i _ => (gibbs_pos K b i).ne'
  have hd' : Dominated q p := fun i _ => (gibbs_pos K a i).ne'
  have hpq : p ≠ q := by
    intro h
    have he (l : I) := congrArg Real.log (congrFun h l)
    change ∀ l, Real.log (gibbs K a l) = Real.log (gibbs K b l) at he
    have hi := he i
    have hj := he j
    simp only [log_gibbs] at hi hj
    have hz : (b-a)*(K i-K j) = 0 := by linarith
    exact (mul_ne_zero (sub_ne_zero.mpr hab.ne') (sub_ne_zero.mpr hij)) hz
  have hpkl : 0 < kl p q := (kl_nonneg hp hq hd).lt_of_ne (Ne.symm
    ((kl_eq_zero_iff hp hq hd).not.mpr hpq))
  have hqkl : 0 ≤ kl q p := kl_nonneg hq hp hd'
  have he : kl p q + kl q p = (b-a)*(moment K p - moment K q) := by
    have h1 := kl_gibbs K b hp
    have h2 := kl_gibbs K a hq
    have h3 := kl_gibbs K a hp
    have h4 := kl_gibbs K b hq
    change kl p p = _ at h3
    change kl q q = _ at h4
    simp only [kl_self] at h3 h4
    change kl p q = _ at h1
    change kl q p = _ at h2
    nlinarith only [h1,h2,h3,h4]
  have hprod : 0 < (b-a)*(moment K p - moment K q) := he ▸ add_pos_of_pos_of_nonneg hpkl hqkl
  exact sub_pos.mp (pos_of_mul_pos_right hprod (sub_nonneg.mpr hab.le))

private theorem gibbs_mean_continuous (K : I → ℝ) :
    Continuous (fun t => moment K (gibbs K t)) := by
  unfold moment gibbs tilt
  apply continuous_finsetSum
  intro i _
  have hnum : Continuous (fun t => (1:ℝ) * Real.exp (-t * K i)) := by fun_prop
  have hden : Continuous (fun t => partition (fun _ => 1) (fun j => -t * K j)) := by
    unfold partition
    fun_prop
  exact (hnum.div hden fun t => (partition_pos (fun _ => zero_lt_one) _).ne').mul continuous_const

omit [Nonempty I] in
/-- Centering by the least complexity leaves the normalised weights unchanged. -/
private theorem gibbs_center (K : I → ℝ) (m t : ℝ) (i : I) :
    gibbs K t i = tilt (fun _ => 1) (fun j => t * (m-K j)) i := by
  unfold gibbs tilt partition
  simp_rw [one_mul, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
    ← Finset.mul_sum, show ∀ j, -(t * K j) = -t * K j by intro j; ring]
  exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm

omit [Nonempty I] in
theorem gibbs_mean_limit (K : I → ℝ) (m : ℝ) (hm : ∀ i, m ≤ K i)
    (ha : ∃ i, K i = m) : Tendsto (fun t => moment K (gibbs K t)) atTop (𝓝 m) := by
  classical
  let e (i : I) : ℝ := if K i = m then 1 else 0
  have hn (i : I) : Tendsto (fun t : ℝ => Real.exp (t * (m-K i))) atTop (𝓝 (e i)) := by
    by_cases hi : K i = m
    · simp [hi,e]
    have hd := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_mul_const_of_neg
      (show m - K i < 0 from sub_neg.mpr ((hm i).lt_of_ne (Ne.symm hi)))
    rw [show e i = 0 by simp [e,hi]]
    exact Real.tendsto_exp_atBot.comp hd
  have hden := tendsto_finsetSum Finset.univ fun i _ => hn i
  obtain ⟨i, hi⟩ := ha
  have hz : 0 < ∑ i, e i := (show 0 < e i by simp [e,hi]).trans_le
    (Finset.single_le_sum (fun j _ => by dsimp [e]; split <;> norm_num) (Finset.mem_univ i))
  have hc (j : I) : Tendsto (fun t : ℝ => gibbs K t j * K j) atTop
      (𝓝 (e j / (∑ i, e i) * K j)) := by
    simp_rw [gibbs_center K m, tilt, partition, one_mul]
    exact ((hn j).div hden hz.ne').mul_const _
  have ht := tendsto_finsetSum Finset.univ fun j _ => hc j
  have he (j : I) : e j / (∑ i, e i) * K j = e j / (∑ i, e i) * m := by
    by_cases hj : K j = m <;> simp [e,hj]
  rw [show (∑ j, e j / (∑ i, e i) * K j) = m by
    simp_rw [he]
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hz.ne', one_mul]] at ht
  exact ht

/-- §11.5 middle regime: there is one positive multiplier and one maximum
entropy law. The strict order follows from KL itself rather than derivatives. -/
theorem complexity_interior (K : I → ℝ) (m c : ℝ) (hm : ∀ i, m ≤ K i)
    (ha : ∃ i, K i = m) (hmc : m < c) (hca : c < moment K (uniform I)) :
    ∃! t : ℝ, 0 < t ∧ moment K (gibbs K t) = c ∧
      ∀ q, IsLaw q → moment K q ≤ c →
        entropy q ≤ entropy (gibbs K t) ∧ (entropy q = entropy (gibbs K t) ↔ q = gibbs K t) := by
  obtain ⟨i, hi⟩ := ha
  have hj : ∃ j, K j ≠ m := by
    by_contra! hn
    have he : moment K (uniform I) = m := by
      simp only [moment, hn, ← Finset.sum_mul, (uniform_isLaw (ι := I)).2, one_mul]
    linarith
  obtain ⟨j, hj⟩ := hj
  have hstrict := gibbs_mean_strictAnti K (show K i ≠ K j by rw [hi]; exact hj.symm)
  have hev := (gibbs_mean_limit K m hm ⟨i,hi⟩).eventually (eventually_lt_nhds hmc)
  obtain ⟨T,hT,htop⟩ := (hev.and (eventually_gt_atTop (0:ℝ))).exists
  have hlo : c < moment K (gibbs K 0) := by rwa [gibbs_zero]
  obtain ⟨t,ht,hval⟩ := intermediate_value_Icc' htop.le (gibbs_mean_continuous K).continuousOn
    (show c ∈ Set.Icc (moment K (gibbs K T)) (moment K (gibbs K 0)) from ⟨hT.le,hlo.le⟩)
  change moment K (gibbs K t) = c at hval
  have ht0 : 0 < t := ht.1.lt_of_ne (fun h => (ne_of_gt hlo) (h ▸ hval))
  refine ⟨t,⟨ht0,hval,?_⟩,fun u hu => hstrict.injective (hu.2.1.trans hval.symm)⟩
  intro q hq hqcap
  let p := gibbs K t
  have hp := gibbs_law K t
  have hd : Dominated q p := fun k _ => (gibbs_pos K t k).ne'
  have hkq := kl_gibbs K t hq
  have hkp := kl_gibbs K t hp
  change kl p p = _ at hkp
  rw [kl_self, hval] at hkp
  have hcost := mul_le_mul_of_nonneg_left hqcap ht0.le
  have hnn := kl_nonneg hq hp hd
  refine ⟨by change entropy q ≤ entropy p; linarith, ?_⟩
  change entropy q = entropy p ↔ q = p
  constructor
  · intro he
    exact (kl_eq_zero_iff hq hp hd).mp (by linarith)
  · rintro rfl
    rfl
end Complexity

section Retention

/-- §12.1: an existing infimum together with its full set of attainments,
including the empty set when the infimum is approached but not reached. -/
theorem all_attainments {A B : Type*} [PartialOrder B] (D : A → B) (C : Set A)
    {b : B} (hb : IsGLB (D '' C) b) :
    minimizers D C = {q | q ∈ C ∧ D q = b} := by
  ext q
  constructor
  · rintro ⟨hq,hmin⟩
    refine ⟨hq, le_antisymm (hb.2 ?_) (hb.1 ⟨q,hq,rfl⟩)⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hmin r hr
  · rintro ⟨hq,he⟩
    exact ⟨hq,fun r hr => he.symm ▸ hb.1 ⟨r,hr,rfl⟩⟩

/-- The support-constrained comparison has a well-defined finite infimum
for *any* finite-simplex feasible set with a finite-cost member. -/
theorem finite_retention_certificate {I : Type*} [Fintype I] {p : I → ℝ}
    (hp : IsLaw p) (C : Set (I → ℝ)) (hC : ∀ q ∈ C, IsLaw q)
    (hne : ∃ q ∈ C, Dominated q p) :
    ∃ b : ℝ, IsGLB ((fun q => kl q p) '' (C ∩ {q | Dominated q p})) b ∧
      minimizers (fun q => updateCost q p) C = {q | q ∈ C ∧ Dominated q p ∧ kl q p = b} := by
  let F := C ∩ {q | Dominated q p}
  let V := (fun q => kl q p) '' F
  obtain ⟨q,hq,hqd⟩ := hne
  have hn : V.Nonempty := ⟨kl q p, q, ⟨hq,hqd⟩,rfl⟩
  have hlo : BddBelow V := ⟨0, by rintro _ ⟨r,hr,rfl⟩; exact kl_nonneg (hC r hr.1) hp hr.2⟩
  have hi := isGLB_csInf hn hlo
  refine ⟨sInf V, hi, ?_⟩
  have hmap := all_attainments (fun r => kl r p) F hi
  ext r
  constructor
  · rintro ⟨hr,hmin⟩
    have hd : Dominated r p := by
      by_contra nh
      have hh : updateCost r p ≤ updateCost q p := hmin q hq
      rw [updateCost_infinite nh, updateCost_finite hqd] at hh
      exact (not_le_of_gt (WithTop.coe_lt_top _)) hh
    have hm : r ∈ minimizers (fun s => kl s p) F := by
      refine ⟨⟨hr,hd⟩,fun s hs => ?_⟩
      simpa only [updateCost_finite hd,updateCost_finite hs.2,WithTop.coe_le_coe] using hmin s hs.1
    rw [hmap] at hm
    exact ⟨hr,hd,hm.2⟩
  · rintro ⟨hr,hd,he⟩
    refine ⟨hr,fun s hs => ?_⟩
    change updateCost r p ≤ updateCost s p
    by_cases hsd : Dominated s p
    · rw [updateCost_finite hd,updateCost_finite hsd,WithTop.coe_le_coe,he]
      exact hi.1 ⟨s,⟨hs,hsd⟩,rfl⟩
    · rw [updateCost_infinite hsd]
      exact le_top

/-- §12.2: exact accounting fixes the full retention correspondence on
every stated supported finite simplex, including ties and nonattainment. -/
theorem accounting_retention {I : Type} [Fintype I] (A : Accounting) {p : I → ℝ}
    (hp : IsLaw p) (C : Set (I → ℝ)) (hC : ∀ q ∈ C, IsLaw q)
    (hpC : ∀ q ∈ C, Dominated q p) :
    minimizers (fun q => A.cost q p) C = minimizers (fun q => kl q p) C := by
  obtain ⟨c,hc,he⟩ := accounting_determines_kl A
  rw [← minimizers_positive_scale (fun q => kl q p) C hc]
  ext x
  constructor <;> rintro ⟨hx,hm⟩ <;> refine ⟨hx,fun y hy => ?_⟩
  · simpa only [he (hC x hx) hp (hpC x hx), he (hC y hy) hp (hpC y hy)] using hm y hy
  · simpa only [he (hC x hx) hp (hpC x hx), he (hC y hy) hp (hpC y hy)] using hm y hy

/-- §12.3 (i)–(ii): equivalent coordinates transport the entire
posterior set and the infinite-cost boundary, not only a chosen optimum. -/
theorem relabel_retention {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (p : I → ℝ) (C : Set (I → ℝ)) :
    (fun q => q ∘ e) '' minimizers (fun q => updateCost q p) C =
      minimizers (fun z => updateCost z (p ∘ e)) ((fun q => q ∘ e) '' C) := by
  have same (q : I → ℝ) : updateCost (q ∘ e) (p ∘ e) = updateCost q p := by
    have hd : Dominated (q ∘ e) (p ∘ e) ↔ Dominated q p := by
      exact ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩
    by_cases h : Dominated q p
    · rw [updateCost_finite (hd.mpr h), updateCost_finite h, kl_relabel]
    · rw [updateCost_infinite (hd.not.mpr h), updateCost_infinite h]
  ext z
  constructor
  · rintro ⟨q,⟨hq,hm⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩, by rintro _ ⟨r,hr,rfl⟩; simpa only [same] using hm r hr⟩
  · rintro ⟨⟨q,hq,rfl⟩,hm⟩
    exact ⟨q,⟨hq,fun r hr => by simpa only [same] using hm (r ∘ e) ⟨r,hr,rfl⟩⟩,rfl⟩

end Retention

section Product
variable {I J : Type} [Fintype I] [Fintype J]

def productLaw (p : I → ℝ) (r : J → ℝ) : I × J → ℝ :=
  fun a => p a.1 * r a.2

def firstMarginal (w : I × J → ℝ) (i : I) : ℝ := ∑ j, w (i,j)
def secondMarginal (w : I × J → ℝ) (j : J) : ℝ := ∑ i, w (i,j)

theorem firstMarginal_law {w : I × J → ℝ} (hw : IsLaw w) : IsLaw (firstMarginal w) :=
  ⟨fun i => Finset.sum_nonneg fun j _ => hw.1 (i,j), by
    rw [← hw.2, Fintype.sum_prod_type]; rfl⟩

theorem secondMarginal_law {w : I × J → ℝ} (hw : IsLaw w) : IsLaw (secondMarginal w) :=
  ⟨fun j => Finset.sum_nonneg fun i _ => hw.1 (i,j), by
    rw [← hw.2, Fintype.sum_prod_type]
    exact Finset.sum_comm⟩

theorem product_marginals {q : I → ℝ} {r : J → ℝ} (hq : IsLaw q) (hr : IsLaw r) :
    firstMarginal (productLaw q r) = q ∧ secondMarginal (productLaw q r) = r := by
  constructor <;> funext i
  · simp [firstMarginal,productLaw,← Finset.mul_sum,hr.2]
  · simp [secondMarginal,productLaw,← Finset.sum_mul,hq.2]

/-- A finite joint law decomposes into the product of its two marginals
and its dependence. The identity is finite only on prior support. -/
theorem product_cost_split {w : I × J → ℝ} {p : I → ℝ} {r : J → ℝ}
    (hw : IsLaw w) (hdom : Dominated w (productLaw p r)) :
    let q := firstMarginal w
    let s := secondMarginal w
    Dominated q p ∧ Dominated s r ∧ Dominated w (productLaw q s) ∧
      kl w (productLaw p r) =
        kl q p + kl s r + kl w (productLaw q s) := by
  dsimp only
  classical
  let q := firstMarginal w
  let s := secondMarginal w
  have hq (i : I) (j : J) : w (i,j) ≤ q i :=
    Finset.single_le_sum (f := fun j => w (i,j)) (fun k _ => hw.1 (i,k)) (Finset.mem_univ j)
  have hs (i : I) (j : J) : w (i,j) ≤ s j :=
    Finset.single_le_sum (f := fun i => w (i,j)) (fun k _ => hw.1 (k,j)) (Finset.mem_univ i)
  have hqp : Dominated q p := by
    intro i hi hpi
    apply hi
    apply Finset.sum_eq_zero
    intro j _
    by_contra h
    exact hdom (i,j) h (by simp [productLaw,hpi])
  have hsr : Dominated s r := by
    intro j hj hrj
    apply hj
    apply Finset.sum_eq_zero
    intro i _
    by_contra h
    exact hdom (i,j) h (by simp [productLaw,hrj])
  have hqs : Dominated w (productLaw q s) := by
    rintro ⟨i,j⟩ h
    have hz := (hw.1 (i,j)).lt_of_ne h.symm
    exact mul_ne_zero (hz.trans_le (hq i j)).ne' (hz.trans_le (hs i j)).ne'
  refine ⟨hqp,hsr,hqs,?_⟩
  have hform {a : I → ℝ} {b : J → ℝ} (hd : Dominated w (productLaw a b)) :
      kl w (productLaw a b) =
        (∑ ij, w ij * Real.log (w ij)) -
        (∑ i, q i * Real.log (a i)) - ∑ j, s j * Real.log (b j) := by
    rw [kl_eq_log_difference hd, Finset.sum_sub_distrib]
    have he (ij : I × J) : w ij * Real.log (productLaw a b ij) =
        w ij * Real.log (a ij.1) + w ij * Real.log (b ij.2) := by
      by_cases hz : w ij = 0
      · simp [hz]
      · have hh := hd ij hz
        rw [productLaw, Real.log_mul (fun h => hh (by simp [productLaw,h]))
          (fun h => hh (by simp [productLaw,h])), mul_add]
    simp_rw [he, Finset.sum_add_distrib, Fintype.sum_prod_type (f := fun x : I × J =>
      w x * Real.log (a x.1)), Fintype.sum_prod_type (f := fun x : I × J =>
      w x * Real.log (b x.2)), ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun (i : I) (j : J) => w (i,j) * Real.log (b j))]
    simp_rw [← Finset.sum_mul]
    change _ - ((∑ i, q i * Real.log (a i)) + (∑ j, s j * Real.log (b j))) = _
    ring
  change kl w (productLaw p r) = kl q p + kl s r + kl w (productLaw q s)
  rw [hform hdom, hform hqs, kl_eq_log_difference hqp, kl_eq_log_difference hsr]
  simp_rw [Finset.sum_sub_distrib]
  ring

/-- §12.3 (iii): the product of optimal marginals wins jointly, and equality
forces both marginal optimalities and zero candidate mutual information. -/
theorem factorwise_optimal {p q : I → ℝ} {r s : J → ℝ} {w : I × J → ℝ}
    (hq : IsLaw q) (hs : IsLaw s) (hw : IsLaw w)
    (hdq : Dominated q p) (hds : Dominated s r) (hdw : Dominated w (productLaw p r))
    (hmin₁ : kl q p ≤ kl (firstMarginal w) p)
    (hmin₂ : kl s r ≤ kl (secondMarginal w) r) :
    kl (productLaw q s) (productLaw p r) ≤ kl w (productLaw p r) ∧
    (kl (productLaw q s) (productLaw p r) = kl w (productLaw p r) ↔
      kl q p = kl (firstMarginal w) p ∧ kl s r = kl (secondMarginal w) r ∧
      w = productLaw (firstMarginal w) (secondMarginal w)) := by
  have ha := firstMarginal_law hw
  have hb := secondMarginal_law hw
  obtain ⟨_,_,hd,he⟩ := product_cost_split hw hdw
  have ht : kl (productLaw q s) (productLaw p r) = kl q p + kl s r := by
    change kl (fun a : I × J => q a.1 * s a.2) (fun a => p a.1 * r a.2) = _
    rw [kl_chain q p (fun _ => s) (fun _ => r) (fun _ => hs) hdq (fun _ _ => hds)]
    simp [← Finset.sum_mul, hq.2]
  have hform : IsLaw (productLaw (firstMarginal w) (secondMarginal w)) := joint_law ha (fun _ => hb)
  have hn := kl_nonneg hw hform hd
  rw [ht,he]
  refine ⟨by linarith,?_⟩
  constructor
  · intro h
    refine ⟨by linarith,by linarith,(kl_eq_zero_iff hw hform hd).mp (by linarith)⟩
  · rintro ⟨h1,h2,h3⟩
    have hz : kl w (productLaw (firstMarginal w) (secondMarginal w)) = 0 := h3 ▸ kl_self _
    linarith
end Product

/-- Simultaneous projection is unchanged by the order in which the
constraints are stated. This also covers zero prior weights. -/
theorem joint_order {I : Type*} [Fintype I] (p : I → ℝ) (C D : Set (I → ℝ)) :
    minimizers (fun q => updateCost q p) (C ∩ D) =
      minimizers (fun q => updateCost q p) (D ∩ C) := by rw [Set.inter_comm C D]

section ActualSupport
variable {I : Type*} [Fintype I]

/-- Delete rather than impute the inaccessible coordinates of the prior. -/
abbrev Support (p : I → ℝ) := {i // p i ≠ 0}

def supportedRestrict (p q : I → ℝ) (i : Support p) : ℝ := q i.val

def supportedExtend (p : I → ℝ) (u : Support p → ℝ) (i : I) : ℝ := by
  classical
  exact if h : p i ≠ 0 then u ⟨i,h⟩ else 0

omit [Fintype I] in
theorem supportedExtend_dominated (p : I → ℝ) (u : Support p → ℝ) :
    Dominated (supportedExtend p u) p := by
  classical
  intro i hi hp
  exact hi (by simp [supportedExtend,hp])

omit [Fintype I] in
private theorem restrict_extend (p : I → ℝ) (u : Support p → ℝ) :
    supportedRestrict p (supportedExtend p u) = u := by
  classical
  funext i
  simp [supportedRestrict,supportedExtend,i.property]

private theorem sum_on_support (p : I → ℝ) (f : I → ℝ)
    (h : ∀ i, p i = 0 → f i = 0) :
    (∑ i : Support p, f i.val) = ∑ i, f i := by
  classical
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => p i ≠ 0) f
  have hz : (∑ i : {i // ¬ p i ≠ 0}, f i.val) = 0 := Finset.sum_eq_zero
    fun i _ => h i.val (not_ne_iff.mp i.property)
  rwa [hz, add_zero] at he

private theorem law_on_support {p q : I → ℝ} (hq : Dominated q p) :
    IsLaw (supportedRestrict p q) ↔ IsLaw q := by
  classical
  have hz (i : I) (hp : p i = 0) : q i = 0 := by by_contra h; exact hq i h hp
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : p i = 0
      · simp [hz i hi]
      · exact h.1 ⟨i,hi⟩
    · have h2 := h.2
      change ∑ i : Support p, q i.val = 1 at h2
      rwa [sum_on_support p q hz] at h2
  · rintro ⟨h0,h1⟩
    exact ⟨fun i => h0 i.val,(sum_on_support p q hz).trans h1⟩

private theorem restricted_kl {p q r : I → ℝ} (hq : Dominated q p) :
    kl (supportedRestrict p q) (supportedRestrict p r) = kl q r :=
  sum_on_support p (fun i => q i * Real.log (q i / r i)) (fun i hi => by
    have h0 : q i = 0 := by by_contra hn; exact hq i hn hi
    simp [h0])

private theorem moments_on_support {J : Type*} {f : J → I → ℝ} {c : J → ℝ}
    {p q : I → ℝ} (hq : Dominated q p) :
    supportedRestrict p q ∈ momentFamily (fun j => supportedRestrict p (f j)) c ↔
      q ∈ momentFamily f c := by
  classical
  have he (j : J) :
      (∑ i : Support p, supportedRestrict p q i * supportedRestrict p (f j) i) =
        ∑ i, q i * f j i := sum_on_support p (fun i => q i * f j i) (fun i hi => by
          have h0 : q i = 0 := by by_contra hn; exact hq i hn hi
          simp [h0])
  change ((IsLaw (supportedRestrict p q)) ∧ ∀ j, _ = _) ↔ (IsLaw q ∧ ∀ j, _ = _)
  simp only [law_on_support hq, he]

/-- The minimizer and any finite-cost competitor live on the prior face. -/
private theorem minimizer_on_support {p q : I → ℝ} {C : Set (I → ℝ)}
    (hq : q ∈ minimizers (fun x => updateCost x p) C)
    (hf : ∃ r ∈ C, Dominated r p) : Dominated q p := by
  obtain ⟨r,hr,hd⟩ := hf
  by_contra hn
  have hle : updateCost q p ≤ updateCost r p := hq.2 r hr
  rw [updateCost_infinite hn, updateCost_finite hd] at hle
  exact (not_le_of_gt (WithTop.coe_lt_top _)) hle

/-- The moment minimizer on the ambient alphabet is the minimizer on
the actual finite prior support. No mass is created by the restriction. -/
theorem restrict_moment_minimizer {J : Type*} {f : J → I → ℝ} {c : J → ℝ}
    {p r : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hdr : Dominated r p)
    (hr : r ∈ minimizers (fun x => updateCost x p) (momentFamily f c)) :
    supportedRestrict p r ∈ minimizers (fun x => updateCost x (supportedRestrict p p))
      (momentFamily (fun j => supportedRestrict p (f j)) c) := by
  classical
  let P := supportedRestrict p p
  let R := supportedRestrict p r
  let F := momentFamily (fun j => supportedRestrict p (f j)) c
  have hP (i : Support p) : 0 < P i := (hp _).lt_of_ne (Ne.symm i.property)
  change R ∈ minimizers (fun x => updateCost x P) F
  refine ⟨(moments_on_support hdr).2 hr.1,?_⟩
  intro w hw
  let W := supportedExtend p w
  have hW := supportedExtend_dominated p w
  have he : supportedRestrict p W = w := restrict_extend p w
  have hWf : W ∈ momentFamily f c := by
    apply (moments_on_support hW).1
    rw [he]
    exact hw
  have hle : updateCost r p ≤ updateCost W p := hr.2 W hWf
  change updateCost R P ≤ updateCost w P
  rw [updateCost_finite (fun i _ => (hP i).ne'), updateCost_finite (fun i _ => (hP i).ne'),
    WithTop.coe_le_coe, restricted_kl hdr, ← he, restricted_kl hW]
  rwa [updateCost_finite hdr, updateCost_finite hW, WithTop.coe_le_coe] at hle

/-- Exact affine Pythagorean identity on any finite prior support.
Any finite-cost feasible law is also dominated by the first projection. -/
theorem supported_pythagorean {J : Type*} {f : J → I → ℝ} {c : J → ℝ}
    {p q r : I → ℝ} (hp : IsLaw p)
    (hr : r ∈ minimizers (fun x => updateCost x p) (momentFamily f c))
    (hq : q ∈ momentFamily f c) (hqp : Dominated q p) :
    Dominated r p ∧ Dominated q r ∧ kl q p = kl q r + kl r p := by
  classical
  let P := supportedRestrict p p
  let Q := supportedRestrict p q
  let R := supportedRestrict p r
  let F := momentFamily (fun j => supportedRestrict p (f j)) c
  have hrp := minimizer_on_support hr ⟨q,hq,hqp⟩
  have hP (i : Support p) : 0 < P i := (hp.1 _).lt_of_ne (Ne.symm i.property)
  have hQ : Q ∈ F := (moments_on_support hqp).2 hq
  have hR : R ∈ minimizers (fun x => updateCost x P) F :=
    restrict_moment_minimizer hp.1 hrp hr
  have hmin : IsMinOn (facePotential P) F R := by
    apply isMinOn_iff.mpr
    intro w hw
    have hd (z : Support p → ℝ) : Dominated z P := fun i _ => (hP i).ne'
    have lew : updateCost R P ≤ updateCost w P := hR.2 w hw
    rwa [updateCost_finite (hd R), updateCost_finite (hd w), WithTop.coe_le_coe,
      kl_eq_facePotential (hd R), kl_eq_facePotential (hd w)] at lew
  have hd := dominated_by_face_minimizer (convex_momentFamily _ _) (fun z hz => hz.1.1)
    hR.1 hmin hQ
  have hid := kl_pythagorean_moment_projection hP hR hQ
  have v : kl Q P = kl Q R + kl R P := hid
  simp only [Q,R,P,restricted_kl hqp,restricted_kl hrp] at v
  exact ⟨hrp, fun i hi => hd ⟨i,hqp i hi⟩ hi, v⟩

/-- §12.9 one-pass preservation without a full-support assumption on the
prior, either family, or their intersection. One jointly finite point suffices. -/
theorem one_pass_on_support {J K : Type*} {f : J → I → ℝ} {g : K → I → ℝ}
    {a : J → ℝ} {b : K → ℝ} {p r s : I → ℝ} (hp : IsLaw p)
    (hfin : ∃ q ∈ momentFamily f a ∩ momentFamily g b, Dominated q p)
    (hr : r ∈ minimizers (fun q => updateCost q p) (momentFamily f a))
    (hs : s ∈ minimizers (fun q => updateCost q r) (momentFamily g b))
    (hkeep : s ∈ momentFamily f a) :
    s ∈ minimizers (fun q => updateCost q p) (momentFamily f a ∩ momentFamily g b) := by
  obtain ⟨q,hq,hd⟩ := hfin
  obtain ⟨hrp,hqr,_⟩ := supported_pythagorean hp hr hq.1 hd
  have hsr := minimizer_on_support hs ⟨q,hq.2,hqr⟩
  have hsp : Dominated s p := fun i hi => hrp i (hsr i hi)
  refine ⟨⟨hkeep,hs.1⟩,?_⟩
  intro w hw
  change updateCost s p ≤ updateCost w p
  by_cases hwp : Dominated w p
  · obtain ⟨_,hwr,hwEq⟩ := supported_pythagorean hp hr hw.1 hwp
    have hmin : updateCost s r ≤ updateCost w r := hs.2 w hw.2
    rw [updateCost_finite hsr,updateCost_finite hwr,WithTop.coe_le_coe] at hmin
    rw [updateCost_finite hsp,updateCost_finite hwp,WithTop.coe_le_coe,
      (supported_pythagorean hp hr hkeep hsp).2.2, hwEq]
    exact add_le_add_left hmin _
  · rw [updateCost_infinite hwp]
    exact le_top

/-- A commuting pair is a retained-constraint pair: the same final point
is returned by the first family when it is applied last. -/
theorem commuting_one_pass_on_support {J K : Type*} {f : J → I → ℝ} {g : K → I → ℝ}
    {a : J → ℝ} {b : K → ℝ} {p r s t : I → ℝ} (hp : IsLaw p)
    (hfin : ∃ q ∈ momentFamily f a ∩ momentFamily g b, Dominated q p)
    (hr : r ∈ minimizers (fun q => updateCost q p) (momentFamily f a))
    (_ht : t ∈ minimizers (fun q => updateCost q p) (momentFamily g b))
    (hs : s ∈ minimizers (fun q => updateCost q r) (momentFamily g b))
    (hcomm : s ∈ minimizers (fun q => updateCost q t) (momentFamily f a)) :
    s ∈ minimizers (fun q => updateCost q p) (momentFamily f a ∩ momentFamily g b) :=
  one_pass_on_support hp hfin hr hs hcomm.1
end ActualSupport

section Exponential

/-- §11.4 finite exact scope: positivity is required only on the actual
reference face. The existence premise is the given interior optimum; no
independent feature coordinates, unique multipliers, or normalized reference
are required. Unsupportable ambient coordinates contribute zero. -/
theorem interior_tilt_on_support {I J : Type*} [Fintype I] [Fintype J]
    {p r : I → ℝ} {f : J → I → ℝ} {c : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hd : Dominated r p) (hpos : ∀ i, 0 < p i → 0 < r i)
    (hr : r ∈ minimizers (fun q => updateCost q p) (momentFamily f c)) :
    ∃ θ : J → ℝ, r = tilt p (fun i => ∑ j, θ j * f j i) := by
  classical
  let P := supportedRestrict p p
  let R := supportedRestrict p r
  let F := fun j => supportedRestrict p (f j)
  have hP (i : Support p) : 0 < P i := (hp _).lt_of_ne (Ne.symm i.property)
  have hR (i : Support p) : 0 < R i := hpos i.val (hP i)
  obtain ⟨θ,hθ⟩ := interior_projection_is_tilt hP hR (restrict_moment_minimizer hp hd hr)
  let v (i : I) := ∑ j, θ j * f j i
  have hZ : partition P (fun i => ∑ j, θ j * F j i) = partition p v :=
    sum_on_support p (fun i => p i * Real.exp (v i)) (fun i h => by simp [h])
  refine ⟨θ, funext fun i => ?_⟩
  by_cases hi : p i = 0
  · have he : r i = 0 := by by_contra nh; exact hd i nh hi
    simp [tilt,hi,he]
  · have he := congrFun hθ (⟨i,hi⟩ : Support p)
    change r i = (p i * Real.exp (v i)) / partition P (fun i => ∑ j, θ j * F j i) at he
    rwa [hZ] at he

/-- The lower breakpoint used in §11.5 is not an extra assumption: it is
obtained from the same nonempty finite comparison space. -/
theorem complexity_minimum {I : Type*} [Fintype I] [Nonempty I] (K : I → ℝ) :
    ∃ m, (∀ i, m ≤ K i) ∧ ∃ i, K i = m := by
  obtain ⟨i,_,h⟩ := Finset.univ.exists_min_image K Finset.univ_nonempty
  exact ⟨K i,fun j => h j (Finset.mem_univ j),i,rfl⟩

end Exponential

section Branches
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]

/-- Zero branch expense preserves the original conditional. A positive
revised weight does not erase the strictness of the conditional comparison. -/
theorem free_branch_keeps_prior {r s : J → ℝ}
    (hr : IsLaw r) (hs : IsLaw s) (hd : Dominated r s) (d : ℝ) (hdpos : 0 < d) :
    d * kl r s = 0 ↔ r = s := by
  rw [mul_eq_zero, or_iff_right hdpos.ne', kl_eq_zero_iff hr hs hd]

/-- An unrestricted revised marginal equals its old marginal exactly when
all attained row costs coincide. This is a joint-cost result; the original
prior marginal need not be fixed by constraints on the conditionals. -/
theorem marginal_preserved_iff_constant {p : I → ℝ} (hp : IsLaw p)
    (hp0 : ∀ i, 0 < p i) (d : I → ℝ) :
    tilt p (fun i => -d i) = p ↔ ∃ c, ∀ i, d i = c := by
  let Z := partition p (fun i => -d i)
  have hz : 0 < Z := partition_pos hp0 _
  constructor
  · intro he
    refine ⟨-Real.log Z,fun i => ?_⟩
    have hh := congrFun he i
    change p i * Real.exp (-d i) / Z = p i at hh
    have hm := (div_eq_iff hz.ne').mp hh
    have he := mul_left_cancel₀ (hp0 i).ne' hm
    simpa [Real.log_exp] using congrArg (fun t => -Real.log t) he
  · rintro ⟨c,hc⟩
    have he : Z = Real.exp (-c) := by
      simp [Z,partition,hc,← Finset.sum_mul,hp.2]
    funext i
    change p i * Real.exp (-d i) / Z = p i
    rw [he,hc,mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-- §12.3 (iv): equality of joint costs pins down every conditional whose
revised branch has positive mass. An unconstrained row has zero minimum
cost and therefore keeps its old conditional on each such branch. -/
theorem joint_optimizers_exact {p q : I → ℝ} (hp : ∀ i, 0 < p i) (hq : IsLaw q)
    (s r best : I → J → ℝ) (hr : ∀ i, IsLaw (r i)) (hb : ∀ i, IsLaw (best i))
    (hrs : ∀ i, q i ≠ 0 → Dominated (r i) (s i))
    (hbs : ∀ i, Dominated (best i) (s i))
    (hmin : ∀ i, q i ≠ 0 → kl (best i) (s i) ≤ kl (r i) (s i)) :
    let a := tilt p (fun i => -kl (best i) (s i))
    let C := fun m (v : I → J → ℝ) =>
      kl (fun x : I × J => m x.1 * v x.1 x.2) (fun x => p x.1 * s x.1 x.2)
    C q r = C a best ↔ q = a ∧ ∀ i, q i ≠ 0 → kl (r i) (s i) = kl (best i) (s i) := by
  dsimp only
  let d (i : I) := kl (best i) (s i)
  let a := tilt p (fun i => -d i)
  let E (i : I) := q i * (kl (r i) (s i) - d i)
  have hE (i : I) : 0 ≤ E i := by
    by_cases hi : q i = 0
    · simp [E,hi]
    · exact mul_nonneg (hq.1 i) (sub_nonneg.mpr (hmin i hi))
  have ha := tilt_law hp (fun i => -d i)
  have hqa : Dominated q a := fun i _ => (tilt_pos hp _ i).ne'
  have h := Foundation.BranchCostTilt.joint_gap hp hq s r best hr hb hrs hbs
  dsimp only at h
  change _ - _ = kl q a + ∑ i, E i at h
  constructor
  · intro he
    rw [he,sub_self] at h
    have hkl : kl q a = 0 := by linarith [kl_nonneg hq ha hqa,Finset.sum_nonneg (s := Finset.univ) (fun i _ => hE i)]
    refine ⟨(kl_eq_zero_iff hq ha hqa).mp hkl,fun i hi => ?_⟩
    rw [hkl,zero_add] at h
    have hEi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hE j)).mp h.symm i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEi).resolve_left hi)
  · rintro ⟨he,hm⟩
    have hs : ∑ i, E i = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : q i = 0
      · simp [E,hi]
      · simp [E,d,hm i hi]
    rw [show kl q a = 0 from he ▸ kl_self _,hs,add_zero] at h
    exact sub_eq_zero.mp h
end Branches


/-- If the bound is the least complexity, the exact support is the set of
minimizers. This test is also the obstruction to a finite Gibbs multiplier. -/
theorem complexity_boundary {I : Type*} [Fintype I] (K : I → ℝ) (m : ℝ)
    (hm : ∀ i, m ≤ K i) (h : ∃ i, K i = m) :
    let S := Finset.univ.filter fun i => K i = m
    let C := {q : I → ℝ | IsLaw q ∧ moment K q ≤ m}
    minimizers (fun q => -entropy q) C = {uniformFace S} := by
  classical
  let S := Finset.univ.filter fun i => K i = m
  let C := {q : I → ℝ | IsLaw q ∧ moment K q ≤ m}
  obtain ⟨i,hi⟩ := h
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hp : uniformFace S ∈ C := by
    refine ⟨uniformFace_law _ hS,?_⟩
    apply (minimum_support (uniformFace_law _ hS) hm).2
    intro j hj
    simp [uniformFace,S,hj.ne']
  have ht (q : I → ℝ) (hq : q ∈ C) := uniformFace_optimal S hS hq.1 fun j hj => by
    have hne : K j ≠ m := by simpa [S] using hj
    exact (minimum_support hq.1 hm).1 hq.2 j ((hm j).lt_of_ne hne.symm)
  change minimizers (fun q => -entropy q) C = {uniformFace S}
  ext q
  constructor
  · rintro ⟨hq,hmin⟩
    have hle : -entropy q ≤ -entropy (uniformFace S) := hmin _ hp
    exact (ht q hq).2.mp (le_antisymm (ht q hq).1 (neg_le_neg_iff.mp hle))
  · intro hq
    have hq' : q = uniformFace S := hq
    subst q
    exact ⟨hp,fun r hr => neg_le_neg (ht r hr).1⟩

/-- If another cost exceeds the minimum, no finite multiplier has already
reached the boundary face. -/
theorem no_finite_gibbs_at_boundary {I : Type*} [Fintype I] [Nonempty I] (K : I → ℝ)
    (m t : ℝ) (hm : ∀ i, m ≤ K i) (higher : ∃ i, m < K i) :
    m < moment K (gibbs K t) := by
  obtain ⟨i,hi⟩ := higher
  apply lt_of_not_ge
  intro h
  exact (gibbs_pos K t i).ne' ((minimum_support (gibbs_law K t) hm).mp h i hi)

/-- §12.3 (iii): all finite-cost joint minimizers, not just a chosen one,
are products of marginal minimizers. No independence of candidate laws
is assumed; independence is the equality case of zero mutual information. -/
theorem factorwise_full_answer {I J : Type} [Fintype I] [Fintype J]
    {p : I → ℝ} {r : J → ℝ} {C : Set (I → ℝ)} {D : Set (J → ℝ)}
    (hC : ∀ q ∈ C, IsLaw q) (hD : ∀ s ∈ D, IsLaw s)
    {q₀ : I → ℝ} {s₀ : J → ℝ}
    (hq₀ : q₀ ∈ minimizers (fun q => updateCost q p) C)
    (hs₀ : s₀ ∈ minimizers (fun s => updateCost s r) D)
    (hd₁ : Dominated q₀ p) (hd₂ : Dominated s₀ r) :
    let F := {w : I × J → ℝ | IsLaw w ∧ firstMarginal w ∈ C ∧ secondMarginal w ∈ D}
    minimizers (fun w => updateCost w (productLaw p r)) F =
      {w | ∃ q ∈ minimizers (fun q => updateCost q p) C,
        ∃ s ∈ minimizers (fun s => updateCost s r) D, w = productLaw q s} := by
  let F := {w : I × J → ℝ | IsLaw w ∧ firstMarginal w ∈ C ∧ secondMarginal w ∈ D}
  have hpdom {q : I → ℝ} {s : J → ℝ} (hq : Dominated q p) (hs : Dominated s r) :
      Dominated (productLaw q s) (productLaw p r) := by
    rintro ⟨i,j⟩ h
    exact mul_ne_zero (hq i (left_ne_zero_of_mul h)) (hs j (right_ne_zero_of_mul h))
  have hF {q : I → ℝ} {s : J → ℝ} (hq : q ∈ C) (hs : s ∈ D) :
      productLaw q s ∈ F := by
    have ht := product_marginals (hC q hq) (hD s hs)
    exact ⟨joint_law (hC q hq) (fun _ => hD s hs), ht.1.symm ▸ hq,ht.2.symm ▸ hs⟩
  have hstep {q : I → ℝ} {s : J → ℝ}
      (hq : q ∈ minimizers (fun q => updateCost q p) C)
      (hs : s ∈ minimizers (fun s => updateCost s r) D)
      (w : I × J → ℝ) (hw : w ∈ F) (hdw : Dominated w (productLaw p r)) :
      kl (productLaw q s) (productLaw p r) ≤ kl w (productLaw p r) ∧
      (kl (productLaw q s) (productLaw p r) = kl w (productLaw p r) ↔
        kl q p = kl (firstMarginal w) p ∧ kl s r = kl (secondMarginal w) r ∧
        w = productLaw (firstMarginal w) (secondMarginal w)) := by
    have hqd := minimizer_on_support hq ⟨q₀,hq₀.1,hd₁⟩
    have hsd := minimizer_on_support hs ⟨s₀,hs₀.1,hd₂⟩
    obtain ⟨ha,hb,_,_⟩ := product_cost_split hw.1 hdw
    refine factorwise_optimal (hC q hq.1) (hD s hs.1) hw.1 hqd hsd hdw ?_ ?_
    · simpa only [updateCost_finite hqd,updateCost_finite ha,WithTop.coe_le_coe]
        using hq.2 _ hw.2.1
    · simpa only [updateCost_finite hsd,updateCost_finite hb,WithTop.coe_le_coe]
        using hs.2 _ hw.2.2
  change minimizers (fun w => updateCost w (productLaw p r)) F = _
  ext w
  constructor
  · intro hw
    have hf := hF hq₀.1 hs₀.1
    have hdom := hpdom hd₁ hd₂
    have hdw := minimizer_on_support hw ⟨_,hf,hdom⟩
    obtain ⟨hl,he⟩ := hstep hq₀ hs₀ w hw.1 hdw
    have back : kl w (productLaw p r) ≤ kl (productLaw q₀ s₀) (productLaw p r) := by
      simpa only [updateCost_finite hdw,updateCost_finite hdom,WithTop.coe_le_coe] using hw.2 _ hf
    obtain ⟨h1,h2,hprod⟩ := he.mp (le_antisymm hl back)
    obtain ⟨ha,hb,_,_⟩ := product_cost_split hw.1.1 hdw
    refine ⟨firstMarginal w,⟨hw.1.2.1,?_⟩,secondMarginal w,⟨hw.1.2.2,?_⟩,hprod⟩
    · intro q hq
      have hh := hq₀.2 q hq
      simpa only [updateCost_finite hd₁, updateCost_finite ha, ← h1] using hh
    · intro s hs
      have hh := hs₀.2 s hs
      simpa only [updateCost_finite hd₂, updateCost_finite hb, ← h2] using hh
  · rintro ⟨q,hq,s,hs,rfl⟩
    have hd := hpdom (minimizer_on_support hq ⟨q₀,hq₀.1,hd₁⟩)
      (minimizer_on_support hs ⟨s₀,hs₀.1,hd₂⟩)
    refine ⟨hF hq.1 hs.1, fun w hw => ?_⟩
    change updateCost (productLaw q s) (productLaw p r) ≤ updateCost w (productLaw p r)
    by_cases hdw : Dominated w (productLaw p r)
    · simpa only [updateCost_finite hd,updateCost_finite hdw,WithTop.coe_le_coe]
        using (hstep hq hs w hw hdw).1
    · rw [updateCost_infinite hdw]
      exact le_top


/-- A bare argmin of identically infinite scores carries no finite update.
A complete report must record this separately from a genuine tie. -/
theorem all_infinite_is_not_finite {I : Type*} [Fintype I] (p : I → ℝ) (C : Set (I → ℝ))
    (h : ∀ q ∈ C, ¬ Dominated q p) :
    (∀ q ∈ C, updateCost q p = ⊤) ∧
      minimizers (fun q => updateCost q p) C = C := by
  have he (q) (hq : q ∈ C) := updateCost_infinite (h q hq)
  refine ⟨he,?_⟩
  ext q
  exact ⟨fun hq => hq.1, fun hq => ⟨hq, fun r hr => by
    change updateCost q p ≤ updateCost r p
    rw [he _ hq, he _ hr]⟩⟩

/-- §12.9: the simultaneous minimiser exists and is unique from one
jointly finite-divergence witness, even with boundary-only constraints. -/
theorem simultaneous_moment_projection {I J K : Type*} [Fintype I]
    {f : J → I → ℝ} {g : K → I → ℝ} {a : J → ℝ} {b : K → ℝ} {p : I → ℝ}
    (hp : IsLaw p) (hfin : ∃ q ∈ momentFamily f a ∩ momentFamily g b, Dominated q p) :
    ∃! r, r ∈ minimizers (fun q => updateCost q p) (momentFamily f a ∩ momentFamily g b) :=
  existsUnique_kl_projection hp (fun _ h => h.1.1)
    ((isClosed_momentFamily f a).inter (isClosed_momentFamily g b))
    ((convex_momentFamily f a).inter (convex_momentFamily g b)) hfin

/-! ## Kernel dependencies of the paper-facing endpoints -/

#print axioms interior_tilt_on_support
#print axioms complexity_minimum
#print axioms complexity_extremes
#print axioms complexity_boundary
#print axioms no_finite_gibbs_at_boundary
#print axioms gibbs_mean_strictAnti
#print axioms gibbs_mean_limit
#print axioms complexity_interior
#print axioms all_attainments
#print axioms finite_retention_certificate
#print axioms accounting_retention
#print axioms all_infinite_is_not_finite
#print axioms relabel_retention
#print axioms product_cost_split
#print axioms factorwise_full_answer
#print axioms joint_optimizers_exact
#print axioms free_branch_keeps_prior
#print axioms marginal_preserved_iff_constant
#print axioms joint_order
#print axioms simultaneous_moment_projection
#print axioms supported_pythagorean
#print axioms one_pass_on_support
#print axioms commuting_one_pass_on_support

end Foundation.ProjectionExtensions
