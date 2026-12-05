import Mathlib

namespace Foundation.ExactUnderdetermination

/-- Proposition 19.3. The exhibited unobserved input is all the proof uses. -/
theorem finite_record_two_continuations {X Y : Type*} {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (xstar : X)
    (fresh : ∀ i, xstar ≠ x i) (f : X → Y) (agrees : ∀ i, f (x i) = y i)
    [Nontrivial Y] :
    ∃ g : X → Y, (∀ i, g (x i) = y i) ∧ g xstar ≠ f xstar := by
  classical
  obtain ⟨b, hb⟩ := exists_ne (f xstar)
  refine ⟨Function.update f xstar b, ?_, ?_⟩
  · intro i
    rw [Function.update_of_ne (Ne.symm (fresh i)), agrees i]
  · simpa using hb

/-- Theorem 21.6. A history records realized actions and signals; the policy
may randomize, but its action factors depend on the common observed history. -/
def historyWeight {A S : Type*}
    (policy : List (A × S) → A → ℝ) (kernel : List (A × S) → A → S → ℝ)
    (past : List (A × S)) : List (A × S) → ℝ
  | [] => 1
  | (a,s) :: tail =>
    policy past a * kernel past a s * historyWeight policy kernel (past ++ [(a,s)]) tail

/-- Only positive-policy prefixes need equality for a fixed realized history;
the manuscript's agreement on all permitted histories suffices. -/
theorem historyWeight_eq {A S : Type*}
    (policy : List (A × S) → A → ℝ)
    (k₁ k₂ : List (A × S) → A → S → ℝ)
    (same : ∀ h a s, policy h a ≠ 0 → k₁ h a s = k₂ h a s)
    (past trace : List (A × S)) :
    historyWeight policy k₁ past trace = historyWeight policy k₂ past trace := by
  induction trace generalizing past with
  | nil => rfl
  | cons step trace ih =>
    obtain ⟨a,s⟩ := step
    by_cases hz : policy past a = 0
    · simp [historyWeight, hz]
    · simp only [historyWeight, same past a s hz, ih]

/-- Odds are meaningful only at a non-null history and with positive
denominator prior weight. No positivity of each hypothetical trace is assumed. -/
theorem adaptive_odds_unchanged {A S : Type*}
    (policy : List (A × S) → A → ℝ)
    (k₁ k₂ : List (A × S) → A → S → ℝ)
    (same : ∀ h a s, policy h a ≠ 0 → k₁ h a s = k₂ h a s)
    (trace : List (A × S)) (p₁ p₂ Z : ℝ)
    (hp : p₂ ≠ 0) (hZ : Z ≠ 0)
    (htrace : historyWeight policy k₂ [] trace ≠ 0) :
    (p₁ * historyWeight policy k₁ [] trace / Z) /
      (p₂ * historyWeight policy k₂ [] trace / Z) = p₁ / p₂ := by
  rw [historyWeight_eq policy k₁ k₂ same [] trace]
  field_simp

/-- Proposition 21.2 on its proper domain: positive binary prior weights
and a non-null observation. The expression is Bayes' normalized posterior. -/
theorem confirmation_iff_likelihood_order (p a b : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hE : 0 < p * a + (1 - p) * b) :
    p < p * a / (p * a + (1 - p) * b) ↔ b < a := by
  rw [lt_div_iff₀ hE]
  have hfactor : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp')
  have hid : p * a - p * (p * a + (1 - p) * b) = p * (1 - p) * (a - b) := by ring
  rw [← sub_pos, hid]
  exact (mul_pos_iff_of_pos_left hfactor).trans sub_pos

/-- Proposition 21.3's exact four-world probability model.
Conjunction and marginal refer to different events in the same model. -/
theorem confirmation_changes_with_hypothesis :
    let p₁ : ℝ := 45/100
    let p₂ : ℝ := 5/100
    let p₃ : ℝ := 5/100
    let p₄ : ℝ := 45/100
    let l₁ : ℝ := 5/100
    let l₂ : ℝ := 1
    let l₃ : ℝ := 1/100
    let l₄ : ℝ := 1/100
    let z := p₁*l₁+p₂*l₂+p₃*l₃+p₄*l₄
    (0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ 0 ≤ p₄) ∧
    p₁+p₂+p₃+p₄=1 ∧
    (l₁ ∈ Set.Icc 0 1 ∧ l₂ ∈ Set.Icc 0 1 ∧ l₃ ∈ Set.Icc 0 1 ∧ l₄ ∈ Set.Icc 0 1) ∧
    z = 31/400 ∧ (p₁+p₂ < (p₁*l₁+p₂*l₂)/z) ∧ p₁*l₁/z < p₁ := by
  norm_num [Set.mem_Icc]

#print axioms confirmation_changes_with_hypothesis
#print axioms finite_record_two_continuations
#print axioms historyWeight_eq
#print axioms adaptive_odds_unchanged
#print axioms confirmation_iff_likelihood_order

end Foundation.ExactUnderdetermination
