import Edition.RelationalMethod
set_option genInjectivity false
namespace Foundation.Method
universe u v w
structure Problem where
  Language : Type u
  Candidate : Type v
  Output : Type w
  constraints : Language → Prop
  consequence : (Language → Prop) → Language → Prop
  question : Candidate → Language
  report : Candidate → Output
  same : Setoid Output
namespace Problem
def Feasible (P : Problem) (h : P.Candidate) : Prop := P.consequence P.constraints (P.question h)
def fullAnswerByRep (P : Problem) (a : P.Output) : Prop :=
  Foundation.RelationalMethod.answer P.Feasible P.report P.same a
theorem exists_answer_by_rep_iff (P : Problem) :
    (∃ a, P.fullAnswerByRep a) ↔ ∃ h, P.Feasible h :=
  ⟨fun ⟨_,h,hh,_⟩ => ⟨h,hh⟩, fun ⟨h,hh⟩ => ⟨P.report h,h,hh,P.same.refl _⟩⟩
end Problem
end Foundation.Method
#print axioms Foundation.Method.Problem.exists_answer_by_rep_iff
