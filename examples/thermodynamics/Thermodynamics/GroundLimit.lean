import Thermodynamics.FiniteGibbs

/-! Finite third-law equilibrium statement. The zero-temperature state
is the reference measure conditioned on the ground states; counting
measure gives residual entropy log of the ground degeneracy.
No cooling dynamics or operational unattainability theorem. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace Sphere.Thermodynamics.GroundLimit
variable {ι : Type*} [Fintype ι]

def groundWeight (q E : ι → ℝ) (m : ℝ) (i : ι) : ℝ :=
  if E i = m then q i else 0

def groundMass (q E : ι → ℝ) (m : ℝ) : ℝ := ∑ i, groundWeight q E m i

def groundLaw (q E : ι → ℝ) (m : ℝ) (i : ι) : ℝ := groundWeight q E m i / groundMass q E m

def entropy (p : ι → ℝ) : ℝ := ∑ i, -(p i * Real.log (p i))

private theorem groundMass_pos {q E : ι → ℝ} {m : ℝ}
    (hq : ∀ i, 0 < q i) (hex : ∃ i, E i = m) : 0 < groundMass q E m := by
  obtain ⟨j,hj⟩ := hex
  apply Finset.sum_pos'
  · intro i _; simp [groundWeight, ite_nonneg, (hq i).le]
  · exact ⟨j, Finset.mem_univ _, by simpa [groundWeight,hj] using hq j⟩

/-- Gibbs probability is invariant under a common shift of the energy zero. -/
theorem gibbs_shift (q E : ι → ℝ) (β m : ℝ) (i : ι) :
    gibbs q E β i = gibbs q (fun j => E j-m) β i := by
  have hw (j : ι) : q j * Real.exp (-β * E j) =
      Real.exp (-β*m) * (q j * Real.exp (-β*(E j-m))) := by
    rw [mul_left_comm, ←Real.exp_add]
    congr 2
    ring
  simp only [gibbs, partition]
  simp_rw [hw, ←Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

omit [Fintype ι] in
private theorem shifted_weight_lim (q E : ι → ℝ) {m : ℝ}
    (hmin : ∀ i, m ≤ E i) (i : ι) :
    Tendsto (fun β : ℝ => q i * Real.exp (-β * (E i-m))) atTop (𝓝 (groundWeight q E m i)) := by
  by_cases hi : E i=m
  · simp [groundWeight, hi]
  · have hgap : 0 < E i-m := sub_pos.mpr (lt_of_le_of_ne (hmin i) (Ne.symm hi))
    have htop : Tendsto (fun β : ℝ => (E i-m)*β) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hgap).mpr tendsto_id
    have hbot : Tendsto (fun β : ℝ => -β*(E i-m)) atTop atBot := by
      have hn : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
      convert hn.comp htop using 1
      funext b
      simp [mul_comm]
    simpa [groundWeight, hi] using (Real.tendsto_exp_atBot.comp hbot).const_mul (q i)

/-- Complete normalized zero-temperature limit, including biased reference
weights at a degenerate minimum. No differentiation of the partition sum. -/
theorem gibbs_ground_limit {q E : ι → ℝ} {m : ℝ} (hq : ∀ i, 0 < q i)
    (hmin : ∀ i, m ≤ E i) (hex : ∃ i, E i=m) :
    Tendsto (gibbs q E) atTop (𝓝 (groundLaw q E m)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hden : Tendsto (partition q (fun j => E j-m)) atTop (𝓝 (groundMass q E m)) := by
    exact tendsto_finsetSum Finset.univ fun j _ => shifted_weight_lim q E hmin j
  have h := (shifted_weight_lim q E hmin i).div hden (groundMass_pos hq hex).ne'
  change Tendsto (fun β => gibbs q E β i) atTop (𝓝 (groundLaw q E m i))
  simp_rw [gibbs_shift q E _ m i]
  exact h

theorem entropy_ground_limit {q E : ι → ℝ} {m : ℝ} (hq : ∀ i, 0 < q i)
    (hmin : ∀ i, m ≤ E i) (hex : ∃ i, E i=m) :
    Tendsto (fun β : ℝ => entropy (gibbs q E β)) atTop (𝓝 (entropy (groundLaw q E m))) := by
  have h := tendsto_pi_nhds.mp (gibbs_ground_limit hq hmin hex)
  exact tendsto_finsetSum Finset.univ fun i _ =>
    (Real.continuous_mul_log.continuousAt.tendsto.comp (h i)).neg

def groundCount (E : ι → ℝ) (m : ℝ) : ℕ := (Finset.univ.filter fun i => E i=m).card

theorem counting_ground_entropy (E : ι → ℝ) (m : ℝ) (hex : ∃ i, E i=m) :
    entropy (groundLaw (fun _ => 1) E m) = Real.log (groundCount E m) := by
  have hcard : groundMass (fun _ => 1) E m = (groundCount E m : ℝ) := by
    simp [groundMass, groundWeight, groundCount]
  have hpos : 0 < (groundCount E m : ℝ) :=
    hcard ▸ groundMass_pos (fun _ => zero_lt_one) hex
  change (∑ i, -(groundLaw (fun _ => 1) E m i *
    Real.log (groundLaw (fun _ => 1) E m i))) = _
  simp only [groundLaw,hcard,groundWeight]
  have hterm (i : ι) :
      -((if E i = m then 1 else 0) / ↑(groundCount E m) *
        Real.log ((if E i = m then 1 else 0) / ↑(groundCount E m))) =
      if E i=m then -(1 / ↑(groundCount E m) * Real.log (1 / ↑(groundCount E m))) else 0 := by
    split_ifs <;> simp
  simp_rw [hterm, ←Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul]
  change (groundCount E m : ℝ) *
    -(1 / ↑(groundCount E m) * Real.log (1 / ↑(groundCount E m))) = _
  rw [one_div,Real.log_inv]
  field_simp

theorem counting_entropy_limit {E : ι → ℝ} {m : ℝ}
    (hmin : ∀ i, m ≤ E i) (hex : ∃ i, E i=m) :
    Tendsto (fun β : ℝ => entropy (gibbs (fun _ => 1) E β)) atTop
      (𝓝 (Real.log (groundCount E m))) := by
  rw [←counting_ground_entropy E m hex]
  exact entropy_ground_limit (fun _ => zero_lt_one) hmin hex

#print axioms gibbs_shift
#print axioms gibbs_ground_limit
#print axioms entropy_ground_limit
#print axioms counting_ground_entropy
#print axioms counting_entropy_limit
end Sphere.Thermodynamics.GroundLimit
