import Mathlib
open scoped BigOperators
variable {X : Type*} [Fintype X] [Nonempty X]

/-- Strict support survives every strictly positive input exactly
when every output has an incoming positive entry. -/
theorem keeps_support_iff (K : X → X → ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    (∀ p : X → ℝ, (∀ i, 0 < p i) → (∑ i, p i = 1) →
        ∀ j, 0 < ∑ i, p i * K i j) ↔
    ∀ j, ∃ i, 0 < K i j := by
  classical
  constructor
  · intro kept j
    by_contra! absent
    have hc : 0 < (Fintype.card X : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have z : ∀ i, K i j = 0 := fun i => le_antisymm (absent i) (hK i j)
    let p : X → ℝ := fun _ => (Fintype.card X : ℝ)⁻¹
    have pn : ∑ i, p i = 1 := by simp [p, hc.ne']
    have h := kept p (fun _ => inv_pos.mpr hc) pn j
    simp_rw [z, mul_zero, Finset.sum_const_zero] at h
    exact (lt_irrefl 0) h
  · intro cols p hp pn j
    obtain ⟨i, hi⟩ := cols j
    exact lt_of_lt_of_le (mul_pos (hp i) hi)
      (Finset.single_le_sum (fun k _ => mul_nonneg (hp k).le (hK k j)) (Finset.mem_univ i))

#print axioms keeps_support_iff

/-- Independence at two different inverse temperatures forces both mixed
interaction terms to vanish. Here a is the log-reference cross difference,
and b is the energy cross difference on a selected rectangle. -/
theorem no_hidden_interaction (a b β γ : ℝ) (hne : β ≠ γ)
    (h₁ : a - β*b = 0) (h₂ : a - γ*b = 0) : a = 0 ∧ b = 0 := by
  have h : (β - γ)*b = 0 := by linarith only [h₁,h₂]
  have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hz] using h₁, hz⟩

#print axioms no_hidden_interaction
