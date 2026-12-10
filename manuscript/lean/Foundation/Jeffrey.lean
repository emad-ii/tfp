import Foundation.Updating

/-! Jeffrey conditioning is forward KL projection onto fixed partition masses. -/
noncomputable section
namespace Foundation.Information
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Push forward finite weights along a partition label. Empty cells have zero mass. -/
def cellMass (label : ι → κ) (p : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, if label i = j then p i else 0

theorem sum_cellMass (label : ι → κ) (p : ι → ℝ) : ∑ j, cellMass label p j = ∑ i, p i := by
  classical
  unfold cellMass
  rw [Finset.sum_comm]
  simp

omit [Fintype κ] in
private theorem coord_le_cellMass (label : ι → κ) {p : ι → ℝ} (h : ∀ i, 0 ≤ p i) (i : ι) :
    p i ≤ cellMass label p (label i) := by
  have hn (j : ι) : 0 ≤ (if label j = label i then p j else 0) := by split <;> simp [h]
  simpa [cellMass] using Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

theorem cellMass_isLaw (label : ι → κ) {p : ι → ℝ} (hp : IsLaw p) : IsLaw (cellMass label p) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => ?_, (sum_cellMass label p).trans hp.2⟩
  split <;> simp [hp.1]

/-- Averaging a cellwise-constant function depends only on the marginal. -/
theorem cell_expectation (label : ι → κ) (p : ι → ℝ) (g : κ → ℝ) :
    ∑ i, p i * g (label i) = ∑ j, cellMass label p j * g j := by
  classical
  unfold cellMass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Replace only the cell masses. Zero requested masses and null prior cells
are permitted when the requested marginal is dominated by the old marginal. -/
def jeffrey (label : ι → κ) (p : ι → ℝ) (m : κ → ℝ) (i : ι) : ℝ :=
  p i * (m (label i) / cellMass label p (label i))

omit [Fintype κ] in
theorem cellMass_jeffrey (label : ι → κ) {p : ι → ℝ} {m : κ → ℝ}
    (hs : Dominated m (cellMass label p)) : cellMass label (jeffrey label p m) = m := by
  funext j
  have h (i : ι) : (if label i = j then jeffrey label p m i else 0) =
      (if label i = j then p i else 0) * (m j / cellMass label p j) := by
    by_cases hi : label i = j <;> simp [jeffrey, hi]
  change (∑ i, if label i = j then jeffrey label p m i else 0) = _
  simp_rw [h]
  rw [← Finset.sum_mul]
  change cellMass label p j * (m j / cellMass label p j) = m j
  by_cases hm : m j = 0
  · simp [hm]
  · field_simp [hs j hm]

def marginalFamily (label : ι → κ) (m : κ → ℝ) : Set (ι → ℝ) :=
  {q | IsLaw q ∧ cellMass label q = m}

theorem jeffrey_mem (label : ι → κ) {p : ι → ℝ} {m : κ → ℝ} (hp : IsLaw p) (hm : IsLaw m)
    (hs : Dominated m (cellMass label p)) : jeffrey label p m ∈ marginalFamily label m := by
  have hr := cellMass_jeffrey label hs
  refine ⟨⟨fun i => mul_nonneg (hp.1 i) (div_nonneg (hm.1 _) ((cellMass_isLaw label hp).1 _)), ?_⟩, hr⟩
  rw [← sum_cellMass label, hr, hm.2]

/-- The exact decomposition into within-family change and the unavoidable
cost of replacing the marginal. Candidate and reference zeros are supported. -/
theorem jeffrey_decomposition (label : ι → κ) {p q : ι → ℝ} {m : κ → ℝ}
    (hp : IsLaw p) (hm : IsLaw m) (hs : Dominated m (cellMass label p))
    (hq : q ∈ marginalFamily label m) (hd : Dominated q p) :
    Dominated q (jeffrey label p m) ∧ kl q p = kl q (jeffrey label p m) + kl (jeffrey label p m) p := by
  let r := jeffrey label p m
  have hr : r ∈ marginalFamily label m := jeffrey_mem label hp hm hs
  have hrd : Dominated r p := fun i hi h => hi (by simp [r, jeffrey, h])
  let g := fun j => Real.log (m j / cellMass label p j)
  have hnz {x : ι → ℝ} (hx : x ∈ marginalFamily label m) {i : ι} (hi : x i ≠ 0) : m (label i) ≠ 0 := by
    have hle := coord_le_cellMass label hx.1.1 i
    rw [hx.2] at hle
    exact (lt_of_lt_of_le (lt_of_le_of_ne (hx.1.1 i) (Ne.symm hi)) hle).ne'
  have hdqr : Dominated q r := fun i hi => mul_ne_zero (hd i hi) (div_ne_zero (hnz hq hi) (hs _ (hnz hq hi)))
  refine ⟨hdqr, kl_pythagorean_of_expectation hdqr hrd ?_⟩
  have hident {x : ι → ℝ} (hx : x ∈ marginalFamily label m) (hxp : Dominated x p) :
      (∑ i, x i * (Real.log (r i) - Real.log (p i))) = ∑ j, m j * g j := by
    rw [← hx.2, ← cell_expectation]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · unfold r jeffrey
      rw [Real.log_mul (hxp i hi) (div_ne_zero (hnz hx hi) (hs _ (hnz hx hi)))]
      dsimp [g]
      ring
  exact (hident hq hd).trans (hident hr hrd).symm

theorem jeffrey_projection (label : ι → κ) {p : ι → ℝ} {m : κ → ℝ} (hp : IsLaw p)
    (hm : IsLaw m) (hs : Dominated m (cellMass label p)) :
    minimizers (fun q => updateCost q p) (marginalFamily label m) = {jeffrey label p m} := by
  let r := jeffrey label p m
  have hr : r ∈ marginalFamily label m := jeffrey_mem label hp hm hs
  have hrd : Dominated r p := fun i hi h => hi (by simp [r, jeffrey, h])
  ext q
  change (q ∈ marginalFamily label m ∧ ∀ y ∈ marginalFamily label m, updateCost q p ≤ updateCost y p) ↔ q = r
  constructor
  · rintro ⟨hq, hmin⟩
    have hle := hmin r hr
    rw [updateCost_finite hrd] at hle
    by_cases hd : Dominated q p
    · rw [updateCost_finite hd, WithTop.coe_le_coe] at hle
      obtain ⟨hqr, heq⟩ := jeffrey_decomposition label hp hm hs hq hd
      exact (kl_eq_zero_iff hq.1 hr.1 hqr).1 (le_antisymm (by linarith) (kl_nonneg hq.1 hr.1 hqr))
    · rw [updateCost_infinite hd] at hle
      exact False.elim ((WithTop.coe_lt_top _).not_ge hle)
  · rintro rfl
    refine ⟨hr, fun y hy => ?_⟩
    rw [updateCost_finite hrd]
    by_cases hd : Dominated y p
    · rw [updateCost_finite hd, WithTop.coe_le_coe]
      obtain ⟨hyr, heq⟩ := jeffrey_decomposition label hp hm hs hy hd
      linarith [kl_nonneg hy.1 hr.1 hyr]
    · rw [updateCost_infinite hd]
      exact le_top

namespace ConditionalCounterexample
/-- Cell order is (0,0), (0,1), (1,0), (1,1). -/
def prior : Fin 4 → ℝ := fun _ => 1/4
def allowed : Finset (Fin 4) := {0, 2, 3}
def revised : Fin 4 → ℝ := eventCondition prior allowed
def rowMass (q : Fin 4 → ℝ) : ℝ := q 0 + q 1
/-- Only a conditional is prescribed. The positive row mass makes the ratio defined. -/
def fixedConditional : Set (Fin 4 → ℝ) :=
  {q | IsLaw q ∧ 0 < rowMass q ∧ q 0 / rowMass q = 1}

private theorem prior_law : IsLaw prior := by
  constructor
  · intro i; norm_num [prior]
  · norm_num [prior, Fin.sum_univ_succ]

private theorem allowed_mass : 0 < ∑ i ∈ allowed, prior i := by norm_num [allowed, prior]

private theorem revised_mem : revised ∈ fixedConditional := by
  refine ⟨(eventCondition_mem prior_law allowed_mass).1, ?_, ?_⟩ <;>
    norm_num [rowMass, revised, eventCondition, allowed, prior]

private theorem conditional_subset : fixedConditional ⊆ eventFace allowed := by
  intro q hq
  refine ⟨hq.1, fun i hi => ?_⟩
  have h := (div_eq_iff hq.2.1.ne').mp hq.2.2
  have h1 : q 1 = 0 := by dsimp [rowMass] at h; linarith
  fin_cases i <;> simp_all [allowed]

/-- Prescribing one conditional component alone can move its marginal.
The information projection is unique with revised first-row mass 1/3. -/
theorem marginal_changes :
    minimizers (fun q => updateCost q prior) fixedConditional = {revised} ∧
    rowMass prior = 1/2 ∧ rowMass revised = 1/3 := by
  have hall : minimizers (fun q => updateCost q prior) (eventFace allowed) = {revised} :=
    event_projection prior_law allowed_mass
  have hr : revised ∈ minimizers (fun q => updateCost q prior) (eventFace allowed) := by simp [hall]
  refine ⟨?_, ?_, ?_⟩
  · ext q
    change (q ∈ fixedConditional ∧ ∀ y ∈ fixedConditional, updateCost q prior ≤ updateCost y prior) ↔ q = revised
    constructor
    · rintro ⟨hq, hm⟩
      have ham : q ∈ minimizers (fun y => updateCost y prior) (eventFace allowed) :=
        ⟨conditional_subset hq, fun y hy => (hm revised revised_mem).trans (hr.2 y hy)⟩
      simpa [hall] using ham
    · rintro rfl
      exact ⟨revised_mem, fun y hy => hr.2 y (conditional_subset hy)⟩
  · norm_num [rowMass, prior]
  · norm_num [rowMass, revised, allowed, eventCondition, prior]
end ConditionalCounterexample

end Foundation.Information
