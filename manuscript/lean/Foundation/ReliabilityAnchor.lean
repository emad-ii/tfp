import Mathlib
set_option autoImplicit false

namespace IntelligentEpistemology.ReliabilityAnchor

theorem exact_accuracy_fibre (p r : ℝ) (hr : 1/2 ≤ r) :
    (∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ p = (1-r)+(2*r-1)*q) ↔
      (1-r ≤ p ∧ p ≤ r) := by
  constructor
  · rintro ⟨q,hq0,hq1,rfl⟩
    have h : 0 ≤ 2*r-1 := by linarith
    constructor
    · linarith [mul_nonneg h hq0]
    · nlinarith only [mul_nonneg h (sub_nonneg.mpr hq1)]
  · rintro ⟨hp0,hp1⟩
    by_cases hb : r=1/2
    · exact ⟨0,by norm_num,by norm_num,by linarith⟩
    · let q := (p+r-1)/(2*r-1)
      have h : 0 < 2*r-1 := by
        have : 1/2 < r := lt_of_le_of_ne hr (Ne.symm hb)
        linarith
      refine ⟨q,div_nonneg (by linarith) h.le, ?_, ?_⟩
      · exact (div_le_one h).mpr (by linarith)
      · dsimp [q]
        rw [mul_comm (2*r-1),div_mul_cancel₀ _ h.ne']
        ring

theorem calibrated_prevalence_identifies (p q r s : ℝ) (hq : q ≠ 1/2)
    (hr : p = (1-r)+(2*r-1)*q) (hs : p = (1-s)+(2*s-1)*q) :
    r=s := by
  have h : (r-s)*(2*q-1)=0 := by nlinarith [hr,hs]
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact (hq (by linarith)).elim

theorem half_prevalence_forgets (r : ℝ) :
    (1-r)+(2*r-1)*(1/2)=1/2 := by ring

theorem iid_agreement_identifies (r s : ℝ) (hr : 1/2 ≤ r) (hs : 1/2 ≤ s)
    (h : r^2+(1-r)^2 = s^2+(1-s)^2) :
    r=s := by
  have hp : (r-s)*(r+s-1)=0 := by nlinarith [h]
  rcases mul_eq_zero.mp hp with h | h <;> linarith

theorem same_output_different_agreement :
    let q₁ : ℚ := 3/4
    let q₂ : ℚ := 2/3
    let r₁ : ℚ := 3/4
    let r₂ : ℚ := 7/8
    (1-r₁)+(2*r₁-1)*q₁ = 5/8 ∧
    (1-r₂)+(2*r₂-1)*q₂ = 5/8 ∧
    r₁^2+(1-r₁)^2=5/8 ∧
    r₂^2+(1-r₂)^2=25/32 := by norm_num

theorem same_full_pair_different_accuracy :
    let q : ℚ := 17/24
    let e00 : ℚ := 49/80
    let e01 : ℚ := 3/16
    let e11 : ℚ := 1/80
    e00 + 2*e01 + e11 = 1 ∧
    0 ≤ e00 ∧ 0 ≤ e01 ∧ 0 ≤ e11 ∧
    e00+e01 = 4/5 ∧
    (1-q)*e00 + q*e11 = 3/16 ∧
    (1-q)*e01 + q*e01 = 3/16 ∧
    (1-q)*e11 + q*e00 = 7/16 ∧
    (1-(3/4 : ℚ))*(3/4)^2 + (3/4)*(1/4)^2 = 3/16 ∧
    (3/4 : ℚ)*(1/4)=3/16 ∧
    (1-(3/4 : ℚ))*(1/4)^2 + (3/4)*(3/4)^2 = 7/16 := by norm_num

end IntelligentEpistemology.ReliabilityAnchor
