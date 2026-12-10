import Thermodynamics.FourLawCore

namespace Sphere.Thermodynamics
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- A finite stochastic operation preserving the reference contracts
relative entropy. No detailed-balance or strict positivity of the
competitor is necessary. -/
theorem stationary_kl_contracts (K : ι → ι → ℝ) (p q : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (rows : ∀ i, ∑ j, K i j = 1) (stationary : ∀ j, channel K q j = q j) :
    kl (channel K p) q ≤ kl p q := by
  let u : ι → ℝ := fun i => p i / q i
  have row (j : ι) : channel K p j * Real.log (channel K p j / q j) ≤
      ∑ i, q i*K i j*(u i*Real.log (u i)) := by
    let w : ι → ℝ := fun i => q i*K i j / q j
    have norm : ∑ i, w i=1 := by
      simp only [w, ← Finset.sum_div]
      change channel K q j / q j = 1
      rw [stationary,div_self (hq j).ne']
    have value : ∑ i,w i*u i=channel K p j/q j := by
      unfold channel
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w,u]
      field_simp [(hq i).ne',(hq j).ne']
    have hj := convex_row w u
      (fun i => div_nonneg (mul_nonneg (hq i).le (hK i j)) (hq j).le)
      (fun i => div_nonneg (hp i) (hq i).le) norm
    rw [value] at hj
    have hh := mul_le_mul_of_nonneg_left hj (hq j).le
    convert hh using 1
    · field_simp [(hq j).ne']
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      field_simp [(hq j).ne']
  calc
    kl (channel K p) q ≤ ∑ j, ∑ i, q i * K i j * (u i*Real.log (u i)) :=
      Finset.sum_le_sum (fun j _ => row j)
    _ = kl p q := by
      rw [Finset.sum_comm]
      unfold kl
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j, q i * K i j * (u i * Real.log (u i))) =
            (∑ j, K i j) * (q i * (u i * Real.log (u i))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = p i * Real.log (p i / q i) := by
          rw [rows, one_mul]
          dsimp [u]
          field_simp [(hq i).ne']

#print axioms stationary_kl_contracts
end
end Sphere.Thermodynamics
