import Mathlib

/-! Finite Gibbs/MaxEnt determination with an explicit reference measure.
The signs and normalization do not assume a heat bath or a kinetic law. -/
namespace Sphere.Thermodynamics
noncomputable section
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

def kl (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)
def mean (p E : ι → ℝ) : ℝ := ∑ i, p i * E i

theorem atom_gap_strict {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : p ≠ q) :
    p-q < p * Real.log (p/q) := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he]
    simp [hq]
  · have hr : q / p ≠ 1 := by
      intro he
      have := (div_eq_iff hp.ne').mp he
      exact h (by linarith)
    have hl := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp) hr) hp
    have hs : p * (q/p - 1) = q-p := by field_simp
    rw [hs, Real.log_div hq.ne' hp.ne'] at hl
    rw [Real.log_div hp.ne' hq.ne']
    linarith

theorem atom_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p-q ≤ p * Real.log (p/q) := by
  by_cases h : p=q
  · simp [h,hq.ne']
  · exact (atom_gap_strict hp hq h).le

theorem kl_nonneg (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (pn : ∑ i,p i=1) (qn : ∑ i,q i=1) : 0 ≤ kl p q := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => atom_gap (hp i) (hq i))
  simpa only [Finset.sum_sub_distrib,pn,qn,sub_self,kl] using h

theorem kl_positive (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (pn : ∑ i,p i=1) (qn : ∑ i,q i=1) (hne : p ≠ q) : 0 < kl p q := by
  have hex : ∃ j, p j ≠ q j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,hj⟩ := hex
  have h := Finset.sum_lt_sum (s:=Finset.univ)
    (fun i _ => atom_gap (hp i) (hq i))
    ⟨j,Finset.mem_univ j,atom_gap_strict (hp j) (hq j) hj⟩
  simpa only [Finset.sum_sub_distrib,pn,qn,sub_self,kl] using h

def partition (q E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, q i * Real.exp (-β * E i)

def gibbs (q E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  q i * Real.exp (-β * E i) / partition q E β

theorem partition_positive [Nonempty ι] (q E : ι → ℝ) (β : ℝ)
    (hq : ∀ i, 0 < q i) : 0 < partition q E β := by
  unfold partition
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (hq i) (Real.exp_pos _)
  · exact Finset.univ_nonempty

theorem gibbs_positive [Nonempty ι] (q E : ι → ℝ) (β : ℝ)
    (hq : ∀ i, 0 < q i) (i : ι) : 0 < gibbs q E β i :=
  div_pos (mul_pos (hq i) (Real.exp_pos _)) (partition_positive q E β hq)

theorem gibbs_sum [Nonempty ι] (q E : ι → ℝ) (β : ℝ)
    (hq : ∀ i, 0 < q i) : ∑ i, gibbs q E β i = 1 := by
  simp_rw [gibbs]
  rw [← Finset.sum_div]
  change partition q E β / partition q E β = 1
  exact div_self (partition_positive q E β hq).ne'

theorem exact_free_energy_gap [Nonempty ι]
    (p q E : ι → ℝ) (β : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (pn : ∑ i,p i=1) :
    kl p q + β * mean p E + Real.log (partition q E β) =
      kl p (gibbs q E β) := by
  have hpart := partition_positive q E β hq
  have at_i (i : ι) :
      p i * Real.log (p i / q i) + β * (p i * E i) +
          p i * Real.log (partition q E β) =
        p i * Real.log (p i / gibbs q E β i) := by
    rcases (hp i).eq_or_lt with hz | hpi
    · rw [← hz]
      ring
    · rw [Real.log_div hpi.ne' (hq i).ne',
        Real.log_div hpi.ne' (gibbs_positive q E β hq i).ne']
      rw [gibbs,Real.log_div (mul_ne_zero (hq i).ne' (Real.exp_ne_zero _)) hpart.ne',
        Real.log_mul (hq i).ne' (Real.exp_ne_zero _),Real.log_exp]
      ring
  unfold kl mean
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [← mul_one (Real.log (partition q E β)), ← pn, Finset.mul_sum]
  simp_rw [mul_comm (Real.log (partition q E β)), ← Finset.sum_add_distrib, at_i]

theorem gibbs_unique [Nonempty ι] (p q E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (pn : ∑ i,p i=1)
    (h : p ≠ gibbs q E β) :
    kl (gibbs q E β) q + β * mean (gibbs q E β) E <
      kl p q + β * mean p E := by
  have hh := kl_positive p (gibbs q E β) hp (gibbs_positive q E β hq) pn (gibbs_sum q E β hq) h
  rw [← exact_free_energy_gap p q E β hp hq pn] at hh
  have h₀ := exact_free_energy_gap (gibbs q E β) q E β
    (fun i => (gibbs_positive q E β hq i).le) hq (gibbs_sum q E β hq)
  have hz : kl (gibbs q E β) (gibbs q E β) = 0 := by
    unfold kl
    exact Finset.sum_eq_zero fun i _ => by simp [(gibbs_positive q E β hq i).ne']
  rw [hz] at h₀
  linarith

/-- For a prescribed mean realized by the Gibbs law, the only minimizer
of relative entropy is the Gibbs law. No positivity of the competitors is
required at zero-weight atoms. -/
theorem fixed_mean_unique [Nonempty ι] (p q E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (pn : ∑ i,p i=1)
    (hE : mean p E = mean (gibbs q E β) E) (hne : p ≠ gibbs q E β) :
    kl (gibbs q E β) q < kl p q := by
  have h := gibbs_unique p q E β hp hq pn hne
  rw [hE] at h
  linarith

#print axioms kl_nonneg
#print axioms kl_positive
#print axioms gibbs_sum
#print axioms exact_free_energy_gap
#print axioms gibbs_unique
#print axioms fixed_mean_unique
end
end Sphere.Thermodynamics
