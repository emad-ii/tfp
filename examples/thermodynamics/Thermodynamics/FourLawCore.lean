import Thermodynamics.FiniteGibbs

namespace Sphere.Thermodynamics
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The zeroth-law algebra: a common multiplier and an additive energy
give exactly the product distribution under the product reference. -/
theorem product_gibbs (p E : ι → ℝ) (q F : κ → ℝ) (β : ℝ) (i : ι) (j : κ) :
    gibbs (fun u : ι × κ => p u.1 * q u.2) (fun u => E u.1 + F u.2) β (i,j) =
      gibbs p E β i * gibbs q F β j := by
  have h (a : ι) (b : κ) : p a*q b * Real.exp (-β*(E a+F b)) =
      (p a*Real.exp (-β*E a))*(q b*Real.exp (-β*F b)) := by
    rw [mul_add,Real.exp_add]
    ring
  have hZ : partition (fun u : ι × κ => p u.1 * q u.2)
      (fun u => E u.1 + F u.2) β = partition p E β * partition q F β := by
    unfold partition
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [h, Finset.mul_sum]
  simp only [gibbs,hZ,h,mul_div_mul_comm]

/-- The first-law differential: the two terms are changes in populations
and in levels, respectively, for a declared choice of energy zero. -/
theorem energy_balance (p E dp dE : ι → ℝ) (t : ℝ)
    (P L : ℝ → ι → ℝ) (hp : P t = p) (hE : L t = E)
    (hP : ∀ i, HasDerivAt (fun x => P x i) (dp i) t)
    (hL : ∀ i, HasDerivAt (fun x => L x i) (dE i) t) :
    HasDerivAt (fun x => ∑ i, P x i * L x i)
      ((∑ i, dp i * E i) + ∑ i, p i * dE i) t := by
  have h := HasDerivAt.sum (u:=Finset.univ) (fun i _ => (hP i).mul (hL i))
  rw [hp,hE] at h
  rw [← Finset.sum_add_distrib]
  convert h using 1
  funext b
  simp only [Finset.sum_apply, Pi.mul_apply]

/-- Row averaging relative to a stationary reference. 'weight i' is the
conditional equilibrium probability of incoming index i at this output. -/
theorem convex_row (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (n : ∑ i,w i=1) :
    (∑ i,w i*u i) * Real.log (∑ i,w i*u i) ≤
      ∑ i,w i*(u i*Real.log (u i)) := by
  exact Real.convexOn_mul_log.map_sum_le
    (fun i _ => hw i) n (fun i _ => hu i)

def channel (K : ι → ι → ℝ) (p : ι → ℝ) (j : ι) : ℝ :=
  ∑ i, p i * K i j

/-- A strictly positive stationary reference excludes an all-zero output
column. Therefore a positive input cannot reach a zero occupation in one
such step. Reapply to every finite chain, even if the reference changes. -/
theorem preserves_full_support (K : ι → ι → ℝ) (p q : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (stat : ∀ j, channel K q j=q j) (j : ι) :
    0 < channel K p j := by
  have pos : ∃ i, 0 < K i j := by
    by_contra! hh
    have hz : ∀ i,K i j=0 := fun i => le_antisymm (hh i) (hK i j)
    have : q j = 0 := by rw [← stat j]; simp [channel, hz]
    exact (hq j).ne' this
  obtain ⟨i,hi⟩ := pos
  unfold channel
  have hs := Finset.sum_lt_sum (s:=Finset.univ)
    (fun k _ => show (0 : ℝ) ≤ p k * K k j from mul_nonneg (hp k).le (hK k j))
    ⟨i,Finset.mem_univ i,mul_pos (hp i) hi⟩
  simpa using hs

/-- For one fixed reference the same positive lower envelope survives
each step, even along arbitrarily long chains of Gibbs-preserving maps. -/
theorem preserves_lower_envelope (K : ι → ι → ℝ) (p q : ι → ℝ) (c : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hp : ∀ i, c*q i ≤ p i)
    (stat : ∀ j, channel K q j=q j) (j : ι) :
    c*q j ≤ channel K p j := by
  rw [← stat j, channel, channel, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp i) (hK i j)

#print axioms product_gibbs
#print axioms energy_balance
#print axioms convex_row
#print axioms preserves_full_support
#print axioms preserves_lower_envelope
end
end Sphere.Thermodynamics
