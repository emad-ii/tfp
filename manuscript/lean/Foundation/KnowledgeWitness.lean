import Foundation.MU
import Mathlib.Tactic

/-! Mathematical witnesses for the unnumbered Gettier discussion.
The chosen notion of robust route is an input, not a forced
definition of knowledge. No new model definitions are introduced. -/

namespace Foundation.KnowledgeWitness

/-- A shared positive reading in a true and a false world makes
the asserted route unreliable on any relevant class containing both. -/
theorem common_positive_read_fails {W : Type} {Y : Type}
    (relevant : W → Prop) (proposition : W → Prop)
    (readout : W → Y) (accept : Y → Prop)
    (actual rival : W) (hactual : proposition actual)
    (hrival : relevant rival) (hfalse : ¬ proposition rival)
    (hread : readout rival = readout actual) (haccept : accept (readout actual)) :
    proposition actual ∧ ¬ (∀ w, relevant w → accept (readout w) → proposition w) := by
  exact ⟨hactual, fun robust => hfalse (robust rival hrival (hread.symm ▸ haccept))⟩

/-- Removing relevant alternatives preserves established robustness.
Widening the set has no corresponding guarantee. -/
theorem route_on_subset {W : Type} {P A small large : W → Prop}
    (included : ∀ w, small w → large w)
    (robust : ∀ w, large w → A w → P w) :
    ∀ w, small w → A w → P w :=
  fun w hw hA => robust w (included w hw) hA

/-- A two-world witness has the same report and internal acceptance
while the output is true in one world and false in the other. -/
theorem lucky_positive_witness :
    ∃ (p : Bool → Prop) (readout : Bool → Unit) (accept : Unit → Prop),
      p true ∧ ¬ p false ∧ readout true = readout false ∧
      accept (readout true) ∧ accept (readout false) ∧
      ¬ (∀ w, accept (readout w) → p w) := by
  exact ⟨(· = true), (fun _ => ()), (fun _ => True),
    rfl, Bool.noConfusion, rfl, trivial, trivial,
    fun h => Bool.noConfusion (h false trivial)⟩

#print axioms common_positive_read_fails
#print axioms route_on_subset
#print axioms lucky_positive_witness

namespace ActualSuccess
theorem fibre (a b x : ℝ) :
    (0 ≤ x ∧ 0 ≤ a-x ∧ 0 ≤ b-x ∧ 0 ≤ 1-a-b+x) ↔
      max 0 (a+b-1) ≤ x ∧ x ≤ min a b := by
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨h1,h4⟩,⟨h2,h3⟩⟩
    exact ⟨h1,by linarith,by linarith,by linarith⟩

theorem normalize (a b x : ℝ) :
    x+(a-x)+(b-x)+(1-a-b+x)=1 := by ring

theorem conditional (a b x : ℝ) (ha : 0 < a)
    (hl : max 0 (a+b-1) ≤ x) (hh : x ≤ min a b) :
    max 0 (a+b-1)/a ≤ x/a ∧ x/a ≤ min a b/a :=
  ⟨div_le_div_of_nonneg_right hl ha.le,div_le_div_of_nonneg_right hh ha.le⟩

theorem endpoint_values :
    (0:ℝ)/(4/5) = 0 ∧ (1/5:ℝ)/(4/5)=1/4 ∧
    max (0:ℝ) (4/5+1/5-1)=0 ∧ min (4/5:ℝ) (1/5)=1/5 := by
  norm_num [max_def, min_def]


/-- Exact identification of the actual-case counterfactual rate from
the two marginal channel probabilities. The four nonnegative cells are
(x, a-x, b-x, 1-a-b+x); their sum is checked separately. -/
theorem actual_success_fibre (a b r : ℝ) (ha : 0 < a) :
    (∃ x : ℝ, (0 ≤ x ∧ 0 ≤ a-x ∧ 0 ≤ b-x ∧ 0 ≤ 1-a-b+x) ∧ x/a=r) ↔
      max 0 (a+b-1)/a ≤ r ∧ r ≤ min a b/a := by
  constructor
  · rintro ⟨x,h,hx⟩
    obtain ⟨hl,hh⟩ := (fibre a b x).mp h
    rw [←hx]
    exact conditional a b x ha hl hh
  · rintro ⟨hl,hh⟩
    refine ⟨r*a, (fibre a b (r*a)).mpr ⟨?_,?_⟩, ?_⟩
    · exact (div_le_iff₀ ha).mp hl
    · exact (le_div_iff₀ ha).mp hh
    · exact mul_div_cancel_right₀ r ha.ne'

/-- The two endpoint couplings are genuine joint tables with the same
marginal report probabilities and different actual-case rates. -/
theorem same_channel_distinct_attribution :
    (∃ x : ℝ, (0 ≤ x ∧ 0 ≤ (4/5:ℝ)-x ∧ 0 ≤ (1/5:ℝ)-x ∧
      0 ≤ 1-(4/5:ℝ)-(1/5:ℝ)+x) ∧ x/(4/5:ℝ)=0) ∧
    (∃ x : ℝ, (0 ≤ x ∧ 0 ≤ (4/5:ℝ)-x ∧ 0 ≤ (1/5:ℝ)-x ∧
      0 ≤ 1-(4/5:ℝ)-(1/5:ℝ)+x) ∧ x/(4/5:ℝ)=1/4) := by
  constructor
  · exact (actual_success_fibre (4/5) (1/5) 0 (by norm_num)).mpr (by norm_num [max_def,min_def])
  · exact (actual_success_fibre (4/5) (1/5) (1/4) (by norm_num)).mpr (by norm_num [max_def,min_def])

#print axioms actual_success_fibre
#print axioms same_channel_distinct_attribution
#print axioms normalize

end ActualSuccess

end Foundation.KnowledgeWitness
