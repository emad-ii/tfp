import Foundation.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact

/-! Finite directed KL projection, including a reference on a proper support face. -/
noncomputable section
namespace Foundation.Information

open Finset
variable {ι : Type*} [Fintype ι]

/-- Off the reference support the cost is infinite. Lean's totalized logarithm is
only used to compute the finite sum after checking absolute continuity. -/
def updateCost (q p : ι → ℝ) : WithTop ℝ := by
  classical
  exact if Dominated q p then ↑(kl q p) else ⊤

theorem updateCost_finite {q p : ι → ℝ} (h : Dominated q p) :
    updateCost q p = ↑(kl q p) := by classical simp [updateCost, h]

theorem updateCost_infinite {q p : ι → ℝ} (h : ¬ Dominated q p) :
    updateCost q p = ⊤ := by classical simp [updateCost, h]

/-- The full argmin is set-valued even when nothing attains it. -/
def minimizers {α β : Type*} [Preorder β] (f : α → β) (C : Set α) : Set α :=
  {q | q ∈ C ∧ ∀ r ∈ C, f q ≤ f r}

theorem minimizers_strictMono {α β γ : Type*} [LinearOrder β] [Preorder γ]
    (f : α → β) (C : Set α) {g : β → γ} (hg : StrictMono g) :
    minimizers (g ∘ f) C = minimizers f C := by
  ext q
  simp [minimizers, hg.le_iff_le]

theorem minimizers_positive_scale {α : Type*} (f : α → ℝ) (C : Set α)
    {k : ℝ} (hk : 0 < k) : minimizers (fun q => k * f q) C = minimizers f C :=
  minimizers_strictMono f C (fun _ _ h => mul_lt_mul_of_pos_left h hk)

/-- A continuous real extension of finite KL from the dominated face. Its values
outside that face do not describe the cost. -/
def facePotential (p q : ι → ℝ) : ℝ :=
  ∑ i, (q i * Real.log (q i) - q i * Real.log (p i))

theorem kl_eq_facePotential {q p : ι → ℝ} (h : Dominated q p) :
    kl q p = facePotential p q := kl_eq_log_difference h

theorem continuous_facePotential (p : ι → ℝ) : Continuous (facePotential p) := by
  unfold facePotential
  apply continuous_finsetSum
  exact fun i _ => (Real.continuous_mul_log.comp (continuous_apply i)).sub
    ((continuous_apply i).mul continuous_const)

/-- Strictness needs only one coordinate on which the candidates differ. Zero
candidate probabilities are included by strict convexity of `x * log x` on `[0,∞)`. -/
theorem strictConvexOn_facePotential (p : ι → ℝ) {C : Set (ι → ℝ)}
    (hc : Convex ℝ C) (hn : ∀ x ∈ C, ∀ i, 0 ≤ x i) : StrictConvexOn ℝ C (facePotential p) := by
  classical
  refine ⟨hc, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [facePotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have step (i : ι) := Real.convexOn_mul_log.2 (hn x hx i) (hn y hy i) ha.le hb.le hab
  apply Finset.sum_lt_sum
  · intro i _
    have h := step i
    simp only [smul_eq_mul] at h
    linarith only [h]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have h := Real.strictConvexOn_mul_log.2 (hn x hx i) (hn y hy i) hi ha hb hab
    simp only [smul_eq_mul] at h
    linarith only [h]

omit [Fintype ι] in
private theorem isClosed_dominated (p : ι → ℝ) : IsClosed {q | Dominated q p} := by
  have heq : {q | Dominated q p} = ⋂ i ∈ {i | p i = 0}, {q : ι → ℝ | q i = 0} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Dominated]
    exact forall_congr' fun i => not_imp_not
  rw [heq]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

omit [Fintype ι] in
private theorem convex_dominated (p : ι → ℝ) : Convex ℝ {q | Dominated q p} := by
  intro x hx y hy a b _ _ _ i hxy hp
  have hx0 : x i = 0 := by_contra fun h => hx i h hp
  have hy0 : y i = 0 := by_contra fun h => hy i h hp
  exact hxy (by simp [hx0, hy0])

/-- Finite closed convex projection for an arbitrary probability prior, including
zeros. One finite-cost feasible point is required. The posterior is uniquely
optimal even against candidates whose cost is infinite. -/
theorem existsUnique_kl_projection {C : Set (ι → ℝ)} {p : ι → ℝ} (_hp : IsLaw p)
    (hlaws : ∀ q ∈ C, IsLaw q) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hfin : ∃ q ∈ C, Dominated q p) :
    ∃! q, q ∈ minimizers (fun x => updateCost x p) C := by
  classical
  let F := C ∩ {q | Dominated q p}
  have hFclosed : IsClosed F := hclosed.inter (isClosed_dominated p)
  have hFconv : Convex ℝ F := hconv.inter (convex_dominated p)
  have hFcompact : IsCompact F := by
    apply (isCompact_Icc (α := ι → ℝ) (a := 0) (b := 1)).of_isClosed_subset hFclosed
    intro q hq
    obtain ⟨hn, hone⟩ := hlaws q hq.1
    refine ⟨hn, fun i => ?_⟩
    change q i ≤ 1
    rw [← hone]
    exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  obtain ⟨q, hq, hmin⟩ := hFcompact.exists_isMinOn (by
    obtain ⟨r, hr, hd⟩ := hfin
    exact ⟨r, hr, hd⟩)
    (continuous_facePotential p).continuousOn
  have hopt : q ∈ minimizers (fun x => updateCost x p) C := by
    refine ⟨hq.1, fun r hr => ?_⟩
    change updateCost q p ≤ updateCost r p
    rw [updateCost_finite hq.2, kl_eq_facePotential hq.2]
    by_cases hd : Dominated r p
    · rw [updateCost_finite hd, kl_eq_facePotential hd, WithTop.coe_le_coe]
      exact hmin ⟨hr, hd⟩
    · rw [updateCost_infinite hd]
      exact le_top
  refine ⟨q, hopt, ?_⟩
  intro r hr
  have hrdom : Dominated r p := by
    by_contra h
    have hle : updateCost r p ≤ updateCost q p := hr.2 q hq.1
    rw [updateCost_infinite h, updateCost_finite hq.2] at hle
    exact (WithTop.coe_lt_top _).not_ge hle
  apply (strictConvexOn_facePotential p hFconv fun x hx => (hlaws x hx.1).1).eq_of_isMinOn
    _ hmin ⟨hr.1, hrdom⟩ hq
  apply isMinOn_iff.mpr
  intro y hy
  have hle : updateCost r p ≤ updateCost y p := hr.2 y hy.1
  rwa [updateCost_finite hrdom, updateCost_finite hy.2, kl_eq_facePotential hrdom,
    kl_eq_facePotential hy.2, WithTop.coe_le_coe] at hle

/-- Three-point identity on nested supports. The third term records precisely
which expected log odds a constraint must fix for Pythagorean equality. -/
theorem kl_three_point {q r p : ι → ℝ} (hqr : Dominated q r) (hrp : Dominated r p) :
    kl q p = kl q r + ∑ i, q i * (Real.log (r i) - Real.log (p i)) := by
  rw [kl_eq_facePotential (fun i hi => hrp i (hqr i hi)), kl_eq_facePotential hqr]
  simp only [facePotential, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Equal expectation of the log reference ratio gives exact Pythagorean
equality. This also covers structural zeros when supports nest. -/
theorem kl_pythagorean_of_expectation {q r p : ι → ℝ}
    (hqr : Dominated q r) (hrp : Dominated r p)
    (hm : (∑ i, q i * (Real.log (r i) - Real.log (p i))) =
      ∑ i, r i * (Real.log (r i) - Real.log (p i))) :
    kl q p = kl q r + kl r p := by
  rw [kl_three_point hqr hrp, hm, kl_eq_facePotential hrp]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A hard event constrains all the mass to its finite outcome set. -/
def eventFace (E : Finset ι) : Set (ι → ℝ) :=
  {q | IsLaw q ∧ ∀ i ∉ E, q i = 0}

/-- Ordinary event conditioning, used below only when the event has positive mass. -/
def eventCondition [DecidableEq ι] (p : ι → ℝ) (E : Finset ι) (i : ι) : ℝ :=
  if i ∈ E then p i / (∑ j ∈ E, p j) else 0

theorem eventCondition_mem [DecidableEq ι] {p : ι → ℝ} (hp : IsLaw p) {E : Finset ι}
    (hm : 0 < ∑ i ∈ E, p i) : eventCondition p E ∈ eventFace E := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [eventCondition, hi]⟩
  · by_cases hi : i ∈ E <;> simp [eventCondition, hi, div_nonneg (hp.1 i) hm.le]
  · simp only [eventCondition, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
      div_self hm.ne']

omit [Fintype ι] in
theorem eventCondition_dominated [DecidableEq ι] (p : ι → ℝ) (E : Finset ι) :
    Dominated (eventCondition p E) p := by
  intro i hi he
  simp [eventCondition, he] at hi

theorem eventFace_dominated_condition [DecidableEq ι] {p q : ι → ℝ} {E : Finset ι}
    (hm : 0 < ∑ i ∈ E, p i) (hq : q ∈ eventFace E) (hd : Dominated q p) :
    Dominated q (eventCondition p E) := by
  intro i hi
  have he : i ∈ E := by_contra fun h => hi (hq.2 i h)
  simpa only [eventCondition, ite_eq_left he] using div_ne_zero (hd i hi) hm.ne'

/-- Event conditioning subtracts a common offset from forward KL on this face. -/
theorem kl_event_decomposition [DecidableEq ι] {p q : ι → ℝ} {E : Finset ι}
    (hm : 0 < ∑ i ∈ E, p i) (hq : q ∈ eventFace E) (hd : Dominated q p) :
    kl q p = kl q (eventCondition p E) - Real.log (∑ i ∈ E, p i) := by
  rw [kl_three_point (eventFace_dominated_condition hm hq hd) (eventCondition_dominated p E)]
  have step (i : ι) : q i * (Real.log (eventCondition p E i) - Real.log (p i)) =
      q i * (-Real.log (∑ j ∈ E, p j)) := by
    by_cases hi : q i = 0
    · simp [hi]
    have he : i ∈ E := by_contra fun h => hi (hq.2 i h)
    rw [eventCondition, ite_eq_left he, Real.log_div (hd i hi) hm.ne']
    ring
  simp_rw [step]
  rw [← Finset.sum_mul, hq.1.2, one_mul, sub_eq_add_neg]

/-- A supported hard event has exactly one KL update, with its usual conditional
probabilities. The reference may have zeros inside or outside the event. -/
theorem event_projection [DecidableEq ι] {p : ι → ℝ} (hp : IsLaw p) {E : Finset ι}
    (hm : 0 < ∑ i ∈ E, p i) :
    minimizers (fun q => updateCost q p) (eventFace E) = {eventCondition p E} := by
  let r := eventCondition p E
  have hr : r ∈ eventFace E := eventCondition_mem hp hm
  have hrp : Dominated r p := eventCondition_dominated p E
  have hself : kl r r = 0 := (kl_eq_zero_iff hr.1 hr.1 (fun _ h => h)).2 rfl
  have hbase : kl r p = -Real.log (∑ i ∈ E, p i) := by
    simpa [r, hself] using (kl_event_decomposition hm hr hrp)
  ext q
  change (q ∈ eventFace E ∧ ∀ y ∈ eventFace E, updateCost q p ≤ updateCost y p) ↔ q = r
  constructor
  · rintro ⟨hq, hmin⟩
    have hle := hmin r hr
    rw [updateCost_finite hrp] at hle
    by_cases hd : Dominated q p
    · rw [updateCost_finite hd, WithTop.coe_le_coe] at hle
      have hdecomp : kl q p = kl q r - _ := kl_event_decomposition hm hq hd
      have hqr : Dominated q r := eventFace_dominated_condition hm hq hd
      apply (kl_eq_zero_iff hq.1 hr.1 hqr).1
      linarith [kl_nonneg hq.1 hr.1 hqr]
    · rw [updateCost_infinite hd] at hle
      exact False.elim ((WithTop.coe_lt_top _).not_ge hle)
  · rintro rfl
    refine ⟨hr, fun y hy => ?_⟩
    rw [updateCost_finite hrp]
    by_cases hd : Dominated y p
    · rw [updateCost_finite hd, WithTop.coe_le_coe, hbase, kl_event_decomposition hm hy hd]
      linarith [kl_nonneg hy.1 hr.1 (eventFace_dominated_condition hm hy hd)]
    · rw [updateCost_infinite hd]
      exact le_top

/-- A prior-null event has no feasible finite-cost candidate. -/
theorem null_event_infinite {p q : ι → ℝ} (hp : IsLaw p) {E : Finset ι}
    (hm : ∑ i ∈ E, p i = 0) (hq : q ∈ eventFace E) : updateCost q p = ⊤ := by
  apply updateCost_infinite
  intro hd
  have hzero (i : ι) : q i = 0 := by
    by_cases he : i ∈ E
    · have hle : p i ≤ ∑ j ∈ E, p j := Finset.single_le_sum (fun j _ => hp.1 j) he
      have hp0 : p i = 0 := le_antisymm (hm ▸ hle) (hp.1 i)
      exact by_contra fun h => hd i h hp0
    · exact hq.2 i he
  have h := hq.1.2
  simp [hzero] at h

/-- A boundary certificate for open constraints: if the excluded reference is
in their closure and all candidates have finite cost, the infimum is zero.
No candidate attains it. -/
theorem excluded_reference_certificate {p : ι → ℝ} {C : Set (ι → ℝ)} (hp : IsLaw p)
    (hlaws : ∀ q ∈ C, IsLaw q) (hdom : ∀ q ∈ C, Dominated q p)
    (htouch : p ∈ closure C) (hout : p ∉ C) :
    IsGLB ((fun q => kl q p) '' C) 0 ∧ minimizers (fun q => updateCost q p) C = ∅ := by
  have hglb : IsGLB ((fun q => kl q p) '' C) 0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact kl_nonneg (hlaws q hq) hp (hdom q hq)
    · intro b hb
      have hclosed : IsClosed {q | b ≤ facePotential p q} :=
        isClosed_le continuous_const (continuous_facePotential p)
      have hsub : C ⊆ {q | b ≤ facePotential p q} := by
        intro q hq
        change b ≤ facePotential p q
        rw [← kl_eq_facePotential (hdom q hq)]
        exact hb ⟨q, hq, rfl⟩
      have hle : b ≤ facePotential p p := closure_minimal hsub hclosed htouch
      rwa [← kl_eq_facePotential (fun _ h => h : Dominated p p), kl_self] at hle
  refine ⟨hglb, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro q hq
  have hd := hdom q hq.1
  have hle : kl q p ≤ 0 := by
    apply hglb.2
    rintro _ ⟨y, hy, rfl⟩
    have h : updateCost q p ≤ updateCost y p := hq.2 y hy
    rwa [updateCost_finite hd, updateCost_finite (hdom y hy), WithTop.coe_le_coe] at h
  have heq := (kl_eq_zero_iff (hlaws q hq.1) hp hd).1 (le_antisymm hle (kl_nonneg (hlaws q hq.1) hp hd))
  exact hout (heq ▸ hq.1)

namespace OpenBinary
/-- In a binary space the second coordinate is determined by the first. -/
def law (t : ℝ) (i : Fin 2) : ℝ := if i = 0 then t else 1-t
def feasible : Set (Fin 2 → ℝ) := {q | IsLaw q ∧ 1/2 < q 0}

private theorem isLaw_of_unit {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsLaw (law t) := by
  constructor
  · intro i
    by_cases hi : i = 0 <;> simp [law, hi, ht.1, sub_nonneg.mpr ht.2]
  · simp [law, Fin.sum_univ_succ]

/-- Paper §11.4: the uniform point is the excluded boundary of the half-open
binary feasible simplex. This identifies the infimum as well as the empty argmin. -/
theorem half_open_certificate :
    law (1/2) ∈ closure feasible ∧ law (1/2) ∉ feasible ∧
    IsGLB ((fun q => kl q (law (1/2))) '' feasible) 0 ∧
    minimizers (fun q => updateCost q (law (1/2))) feasible = ∅ := by
  have hc : Continuous law := continuous_pi fun i => by
    by_cases hi : i = 0 <;> simp [law, hi] <;> fun_prop
  have hclose : (1/2 : ℝ) ∈ closure (Set.Ioo (1/2 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (1/2 : ℝ) ≠ 1)]
    norm_num
  have hsub : law '' Set.Ioo (1/2 : ℝ) 1 ⊆ feasible := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨isLaw_of_unit ⟨(by linarith [ht.1] : 0 ≤ t), ht.2.le⟩, by simpa [law] using ht.1⟩
  have htouch := closure_mono hsub (mem_closure_image hc.continuousAt hclose)
  have hout : law (1/2) ∉ feasible := fun h => lt_irrefl (1/2 : ℝ) (by simpa [law] using h.2)
  refine ⟨htouch, hout, excluded_reference_certificate (isLaw_of_unit (by norm_num)) (fun q hq => hq.1)
    (fun q _ i _ => ?_) htouch hout⟩
  by_cases hi : i = 0 <;> norm_num [law, hi]
end OpenBinary

end Foundation.Information
