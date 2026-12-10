import Edition.Roots
import Edition.Attained

namespace Foundation.Method.RuleBook
universe u
variable {L : Type u} (R : Foundation.Method.RuleBook L)

def theoryProblem (G : L → Prop) : Foundation.Method.Problem where
  Language := L
  Candidate := L
  Output := L
  constraints := G
  consequence := R.Derivable
  question := id
  report := id
  same := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩

/-- The equality-setoid theory has exactly its derivable reports. -/
theorem theory_fullAnswerByRep (G : L → Prop) (p : L) :
    (R.theoryProblem G).fullAnswerByRep p ↔ R.Derivable G p := by
  constructor
  · intro ⟨x,hx,he⟩
    change x = p at he
    exact he ▸ hx
  · exact fun hp => ⟨p,hp,rfl⟩
end Foundation.Method.RuleBook

namespace Foundation.MethodExtensions
inductive CarrollFormula where
  | premise | goal
  | and : CarrollFormula → CarrollFormula → CarrollFormula
  | imp : CarrollFormula → CarrollFormula → CarrollFormula

namespace CarrollFormula
def requirements : Nat → CarrollFormula
  | 0 => and premise (imp premise goal)
  | n+1 => and (requirements n) (imp (requirements n) goal)

def grounds (n : Nat) (c : CarrollFormula) : Prop :=
  c = premise ∨ c = imp premise goal ∨ ∃ i, i < n ∧ c = imp (requirements i) goal

theorem goal_requires_rule (R : Method.RuleBook CarrollFormula) (n : Nat) :
    R.Derivable (grounds n) goal ↔
    ∃ r, R.conclusion r = goal ∧ ∀ i, R.Derivable (grounds n) (R.premise r i) := by
  apply derivable_outside_premises
  rintro (h|h|⟨_,_,h⟩) <;> cases h
end CarrollFormula
end Foundation.MethodExtensions
#print axioms Foundation.Method.RuleBook.theory_fullAnswerByRep
#print axioms Foundation.MethodExtensions.CarrollFormula.goal_requires_rule
