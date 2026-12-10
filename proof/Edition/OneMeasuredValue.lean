import Edition.ObservedDigits
import Edition.FilterNames
set_option genInjectivity false
namespace Edition.MeasuredEntropy
open Probability
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition Mark)
open OperationalProduct (History)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (P : PresentedJoin.Presentation C)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (OperationalProduct.topology C O))
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (distinct : A.atoms.Nodup) (cell : X → E)
variable (cover : Partition B cell A.atoms B.top) (c : K) (z : Mark R c)
variable (prior : ∀ i, History R c (cell i)) (refined : ∀ i, History R (R.after c z.val z.property) (cell i))
variable (r : OperationalInteriorKL.HistoryTrace C R A.atoms cell refined)
variable (s : OperationalInteriorKL.HistoryTrace C R A.atoms cell prior)
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))

include distinct F D r s in
/-- Whenever a Cauchy name is returned by the complete measured history
test, its cut is pointwise identical to the sequence-free Dedekind value. -/
theorem same_value (v : InteriorKL.RealName)
    (result : OperationalInteriorKL.HistoryLimit C R A.atoms cell c z prior refined v) :
    Same (FilterNames.nameCut v) (value C O R P.toLocalLaws A cell cover c z act live) := by
  let a := OperationalInteriorKL.observedTrace C O R P F D A.atoms cell refined r
  let b := OperationalInteriorKL.observedTrace C O R P F D A.atoms cell prior s
  have fitted := (OperationalInteriorKL.every_path_iff C O A.atoms distinct R P F D cell c z prior refined r s v).mp result
  apply FilterNames.agree _ (visible C A.atoms a b) v (cofinal_digits C O R P.toLocalLaws A cell cover c z act live a b)
  intro j
  obtain ⟨T,ok⟩ := close_digits C O R A cell c z a b v fitted j
  refine ⟨T,fun k hk => ?_⟩
  have small := ok k hk
  exact ⟨Nat.mul_comm (v.den k) (visible C A.atoms a b k).den ▸ small.2,Nat.mul_comm (v.den k) (visible C A.atoms a b k).den ▸ small.1⟩

end Edition.MeasuredEntropy
#print axioms Edition.MeasuredEntropy.same_value
