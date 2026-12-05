import Mathlib

open Filter
open scoped Topology

namespace Foundation.PosteriorExponentialBound

/-- The deterministic final step of manuscript §17.2, after uniform
likelihood estimates give the numerator and denominator bounds. -/
theorem ratio_le_of_exponential_bounds {m α β n N D : ℝ}
    (hm : 0 < m)
    (hN : N ≤ Real.exp (-(α*n)))
    (hD : m*Real.exp (-(β*n)) ≤ D) :
    N / D ≤ m⁻¹ * Real.exp (-((α-β)*n)) := by
  have hd0 : 0 < m*Real.exp (-(β*n)) := mul_pos hm (Real.exp_pos _)
  have hd : 0 < D := hd0.trans_le hD
  calc
    N / D ≤ Real.exp (-(α*n)) / D := div_le_div_of_nonneg_right hN hd.le
    _ ≤ Real.exp (-(α*n)) / (m*Real.exp (-(β*n))) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hd0 hD
    _ = m⁻¹ * Real.exp (-((α-β)*n)) := by
      rw [show -((α-β)*n) = -(α*n) - -(β*n) by ring, Real.exp_sub]
      field_simp [hm.ne', (Real.exp_pos (-(β*n))).ne']

theorem posterior_ratio_tendsto_zero {m α β : ℝ} {N D : ℕ → ℝ}
    (hm : 0 < m) (hgap : β < α) (hN0 : ∀ n, 0 ≤ N n)
    (hbounds : ∀ᶠ n in atTop, N n ≤ Real.exp (-(α*(n:ℝ))) ∧
      m*Real.exp (-(β*(n:ℝ))) ≤ D n) :
    Tendsto (fun n ↦ N n / D n) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun n : ℕ ↦ -((α-β)*(n:ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hcast.const_mul_atTop (sub_pos.mpr hgap))
  have hcontrol : Tendsto (fun n : ℕ ↦ m⁻¹ * Real.exp (-((α-β)*(n:ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  apply squeeze_zero' _ _ hcontrol
  · filter_upwards [hbounds] with n hn
    exact div_nonneg (hN0 n)
      ((mul_pos hm (Real.exp_pos _)).trans_le hn.2).le
  · filter_upwards [hbounds] with n hn
    exact ratio_le_of_exponential_bounds hm hn.1 hn.2

#print axioms ratio_le_of_exponential_bounds
#print axioms posterior_ratio_tendsto_zero

end Foundation.PosteriorExponentialBound
