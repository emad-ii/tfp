import Mathlib
set_option autoImplicit false

namespace Foundation.ReferenceInvarianceControl

theorem translated_tilt_density (a t x : ℝ) :
    Real.exp (a*(x-t)) = Real.exp (-a*t)*Real.exp (a*x) := by
  rw [show a*(x-t) = -a*t+a*x by ring,Real.exp_add]

theorem fixed_unit_translation_forces_flat (a : ℝ)
    (h : ∀ x : ℝ, Real.exp (a*(x-1)) = Real.exp (a*x)) : a=0 := by
  have hh := Real.exp_injective (h 0)
  linarith

end Foundation.ReferenceInvarianceControl
