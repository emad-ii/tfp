import Mathlib

namespace Foundation.MaxwellGrid

/-- At an interior maximum of an error column, the massive Jacobi stencil
cannot obey the homogeneous recurrence if the maximum is nonzero. -/
theorem no_nonzero_interior_max {b l x r : ℝ} (hb : 2 < b)
    (h : b * x = l + r) (hl : |l| ≤ |x|) (hr : |r| ≤ |x|) : x = 0 := by
  have hle : b * |x| ≤ 2 * |x| := by
    calc
      b * |x| = |b * x| := by rw [abs_mul, abs_of_pos (by linarith : 0 < b)]
      _ = |l + r| := by rw [h]
      _ ≤ |l| + |r| := abs_add_le _ _
      _ ≤ 2 * |x| := by linarith
  by_contra hx
  have hp := mul_pos (sub_pos.mpr hb) (abs_pos.mpr hx)
  nlinarith

/-- The normalization of the decaying Green column is the source residual. -/
theorem source_residual {b r a q : ℝ} (hchar : b = r + r⁻¹)
    (hnorm : a * (r⁻¹ - r) = q) : b * a - 2 * (a * r) = q := by
  rw [hchar, ← hnorm]
  ring

/-- Reflected exponential covariance factors into one scalar amplitude per side. -/
theorem reflected_factor (a r : ℝ) (j k : ℕ) :
    a * r ^ (j + k) = a * r ^ j * r ^ k := by
  rw [pow_add, mul_assoc]

end Foundation.MaxwellGrid
