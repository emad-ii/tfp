import Mathlib
/-! # What rescaling a reference does (§§11.1–2)
References may be improper. The cost is the paper's integral against the
candidate probability, not the finite-measure f-divergence. The domain in
which the real score is finite is explicit: no undefined integral is
read as zero. The final order-theoretic result applies also when a problem
explicitly specifies an extended-real comparison. -/
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal
noncomputable section
namespace Foundation.PriorReference
variable {Ω Q : Type*} [MeasurableSpace Ω]

def score (p m : Measure Ω) : ℝ := ∫ x, llr p m x ∂p

def finiteScore (p m : Measure Ω) : Prop := p ≪ m ∧ Integrable (llr p m) p

theorem scale_finite_score (p m : Measure Ω) [IsProbabilityMeasure p] [SigmaFinite m]
    (c : ℝ≥0) (hc : c ≠ 0) : finiteScore p (c • m) ↔ finiteScore p m := by
  have hac : p ≪ c • m ↔ p ≪ m := by
    rw [← Measure.coe_nnreal_smul]
    exact ⟨fun h => h.trans smul_absolutelyContinuous, fun h => h.smul_right (by simpa)⟩
  unfold finiteScore
  rw [hac]
  apply and_congr_right
  intro h
  rw [integrable_congr (llr_smul_nnreal_right h c hc)]
  simpa only [sub_eq_add_neg, add_comm] using
    (integrable_add_iff_integrable_right' (f := fun _ : Ω => -Real.log c) (g := llr p m)
      (integrable_const (μ := p) (-Real.log c)))

theorem scale_score (p m : Measure Ω) [IsProbabilityMeasure p] [SigmaFinite m]
    (h : finiteScore p m) (c : ℝ≥0) (hc : c ≠ 0) :
    score p (c • m) = score p m - Real.log c := by
  unfold score
  rw [integral_congr_ae (llr_smul_nnreal_right h.1 c hc), integral_sub h.2 (integrable_const _)]
  simp

theorem relabel_score {Ω' : Type*} [MeasurableSpace Ω'] (e : Ω ≃ᵐ Ω')
    (p m : Measure Ω) [IsProbabilityMeasure p] [SigmaFinite m] (h : p ≪ m) :
    score (p.map e) (m.map e) = score p m := by
  unfold score
  rw [e.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [h.ae_le (e.measurableEmbedding.rnDeriv_map p m)] with x hx
  exact congrArg (fun z : ℝ≥0∞ => Real.log z.toReal) hx

theorem relabel_finite_score {Ω' : Type*} [MeasurableSpace Ω'] (e : Ω ≃ᵐ Ω')
    (p m : Measure Ω) [IsProbabilityMeasure p] [SigmaFinite m] :
    finiteScore (p.map e) (m.map e) ↔ finiteScore p m := by
  have hac : p.map e ≪ m.map e ↔ p ≪ m := by
    refine ⟨fun h => ?_, fun h => e.measurableEmbedding.absolutelyContinuous_map h⟩
    simpa only [e.map_symm_map] using e.symm.measurableEmbedding.absolutelyContinuous_map h
  unfold finiteScore
  rw [hac]
  apply and_congr_right
  intro h
  rw [integrable_map_equiv e]
  apply integrable_congr
  filter_upwards [h.ae_le (e.measurableEmbedding.rnDeriv_map p m)] with x hx
  exact congrArg (fun z : ℝ≥0∞ => Real.log z.toReal) hx

/-- Arbitrary ordered score and domain, including a problem's separately
defined extended-real admissibility convention. -/
def best {K : Type*} [LE K] (D : Set Q) (f : Q → K) : Set Q :=
  {x | x ∈ D ∧ ∀ y ∈ D, f x ≤ f y}

theorem best_iff_no_cheaper {K : Type*} [LinearOrder K] (D : Set Q) (f : Q → K) (x : Q) :
    x ∈ best D f ↔ x ∈ D ∧ ¬ ∃ y ∈ D, f y < f x := by simp [best]

theorem best_empty_iff {K : Type*} [LinearOrder K] (D : Set Q) (f : Q → K) :
    best D f = ∅ ↔ ∀ x ∈ D, ∃ y ∈ D, f y < f x := by
  classical
  simp [Set.eq_empty_iff_forall_notMem, best_iff_no_cheaper]

def completions (P : Q → Measure Ω) (m : Measure Ω) (C : Set Q) : Set Q :=
  best {x | x ∈ C ∧ finiteScore (P x) m} (fun x => score (P x) m)

theorem scale_completions (P : Q → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (m : Measure Ω) [SigmaFinite m] (c : ℝ≥0) (hc : c ≠ 0) (C : Set Q) :
    completions P (c • m) C = completions P m C := by
  ext x
  simp only [completions,best,mem_ofPred_eq, scale_finite_score _ _ c hc]
  apply and_congr_right
  intro hx
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [scale_score _ _ hx.2 c hc, scale_score _ _ hy.2 c hc, sub_le_sub_iff_right]

theorem relabel_completions {Ω' : Type*} [MeasurableSpace Ω'] (e : Ω ≃ᵐ Ω')
    (P : Q → Measure Ω) [∀ x, IsProbabilityMeasure (P x)] (m : Measure Ω) [SigmaFinite m] (C : Set Q) :
    completions (fun x => (P x).map e) (m.map e) C = completions P m C := by
  ext x
  simp only [completions,best,mem_ofPred_eq, relabel_finite_score e]
  apply and_congr_right
  intro hx
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [relabel_score e (P x) m hx.2.1, relabel_score e (P y) m hy.2.1]

/-- The report contains two *different* components. Its first can be empty
because there is no permitted reference or because a permitted reference has
no minimiser. Its second distinguishes these cases. -/
def report {R : Type*} (allow : Set R) (comp : R → Set Q) :
    Set (R × Q) × Set R :=
  ({rx | rx.1 ∈ allow ∧ rx.2 ∈ comp rx.1}, {r | r ∈ allow ∧ comp r = ∅})

theorem scale_report {R : Type*} (P : Q → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ref : R → Measure Ω) [∀ r, SigmaFinite (ref r)] (c : R → ℝ≥0) (hc : ∀ r, c r ≠ 0)
    (C : Set Q) (allow : Set R) :
    report allow (fun r => completions P (c r • ref r) C) =
      report allow (fun r => completions P (ref r) C) := by
  simp_rw [scale_completions _ _ _ (hc _) C]

#print axioms scale_finite_score
#print axioms scale_score
#print axioms relabel_finite_score
#print axioms relabel_completions
#print axioms relabel_score
#print axioms best_iff_no_cheaper
#print axioms best_empty_iff
#print axioms scale_completions
#print axioms scale_report
end Foundation.PriorReference
