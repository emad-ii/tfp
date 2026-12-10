import Edition.WeakPresented
import Edition.ObservedOptimizer
set_option genInjectivity false
namespace Edition.PresentedJoin
open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))

/-- Numeric laws for the actual reader derived from section and joint adherence,
even when no algorithm returns a context hitting a prescribed neighborhood. -/
def countedScale : ReadoutAccountingComposition.Scale R where
  units := rows.index
  null := MarkedAccounting.atNull R C rows
  topPos := fun c => (MarkedAccounting.atTop R C rows c).symm ▸ Nat.zero_lt_succ _
  live := MarkedAccounting.liveIndex R rows
  add := fun c a b h => MarkedAccounting.addition (liftedReader C P R) (hullOrder C P)
    (hullLaws C O P) (hullPartial C O P) (liftedRows C P R rows) c a b (toHull C P h)
  mul := MarkedAccounting.multiplicationOfTable R C rows
    (WeakObservations.table (hullOrder C P) (hullLaws C O P) (liftedReader C P R)
      (hullPartial C O P) (WeakObservations.hullSections C O P F) (WeakObservations.hullJoint C O P R D))

end Edition.PresentedJoin
#print axioms Edition.PresentedJoin.countedScale
