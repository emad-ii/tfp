import Edition.ReadoutHistory
import Edition.RationalSection
import Edition.CalibratedContinuity
set_option genInjectivity false

namespace Edition.DeterminedHistory
open Probability OperationalProduct
open OperationalJoin (OrderLaws PartialLaws)
open OperationalReadout (Events Raw)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)
variable (F : Sections C O f) (D : JointReadings R (topology C O))
include J F D

/-- The upper rational comparisons of ordinary multiplication on the
input cuts characterize the unique represented output, including zero. -/
theorem product (x y z : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔ z = f x y :=
  productOnly C O F (RationalSection.actual_table C O J R F D) x y z

/-- The observed context and event travel through every branch. An
arithmetic answer is compatible precisely when it is the original reading
of the composite experiment. No global additivity, multiplication law,
numerical intermediary, or positive continuity witness is an input. -/
theorem exact {c : K} {a : E} (history : History R c a) (candidate : S) :
    Evaluates C R history candidate ↔ candidate = R.read c a :=
  historyOfTable C O J R F (RationalSection.actual_table C O J R F D) history candidate

theorem conditional {c : K} {a b : E} (positive : R.read c a ≠ G.bottom) (candidate : S) :
    ProductRep (sourceCut C (R.read c a)) (sourceCut C (R.read (R.after c a positive) b))
      (sourceCut C candidate) ↔ candidate = R.read c (B.meet a b) := by
  exact (product C O J R F D _ _ _).trans
    ⟨fun h => h.trans (R.meetRead c a b positive).symm,fun h => h.trans (R.meetRead c a b positive)⟩

end Edition.DeterminedHistory
#print axioms Edition.DeterminedHistory.product
#print axioms Edition.DeterminedHistory.exact
#print axioms Edition.DeterminedHistory.conditional
