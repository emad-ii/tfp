import Edition.WeakClosure
import Edition.HullOperational
set_option genInjectivity false

namespace Edition.WeakObservations
open Probability OperationalProduct OperationalContinuity
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open PresentedJoin (Presentation hull hullOrder hullLaws hullPartial liftedReader)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

theorem hullSections (F : WeakObservations.Sections C O f) :
    WeakObservations.Sections (hullOrder C P) (hullLaws C O P) f :=
  ⟨F.leftMono,F.rightMono,F.leftRange,F.rightRange⟩

/-- A missing joint window at a hull point would miss that window on the
original domain at the very same inputs. No original graph proof is chosen. -/
theorem hullJoint (D : WeakObservations.JointReadings R (topology C O)) :
    WeakObservations.JointReadings (liftedReader C P R) (topology (hullOrder C P) (hullLaws C O P)) := by
  intro z x y r h U V W nu nv nw missed
  apply h.1
  rintro ⟨out,original⟩
  exact D z x y out original U V W nu nv nw missed

include P

theorem presented_product_iff (F : WeakObservations.Sections C O f)
    (D : WeakObservations.JointReadings R (topology C O)) (x y z : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔ z = f x y :=
  WeakObservations.product_iff (hullOrder C P) (hullLaws C O P) (liftedReader C P R)
    (hullPartial C O P) (hullSections C O P F) (hullJoint C O P R D) x y z

theorem presented_continuous (F : WeakObservations.Sections C O f)
    (D : WeakObservations.JointReadings R (topology C O)) :
    Continuous (product (topology C O) (topology C O)).toNeighborhoods
      (topology C O).toNeighborhoods (fun p => f p.1 p.2) :=
  WeakObservations.continuous (hullOrder C P) (hullLaws C O P) (liftedReader C P R)
    (hullPartial C O P) (hullSections C O P F) (hullJoint C O P R D)

/-- Compose the relative section closure and the ambient triple closure on
the original marked grid. Both conclusions concern the same operation. -/
theorem determination_from_closure
    (ml : ∀ y, Monotone (interval C O) (denseInterval C O) (fun x => f x y))
    (mr : ∀ x, Monotone (interval C O) (denseInterval C O) (f x))
    (dl : ∀ y, ClosureRange C O (fun x => f x y)) (dr : ∀ x, ClosureRange C O (f x))
    (joint : NestedClosure C O R) :
    (∀ x y z, ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔ z = f x y) ∧
    Continuous (product (topology C O) (topology C O)).toNeighborhoods
      (topology C O).toNeighborhoods (fun p => f p.1 p.2) := by
  have F : WeakObservations.Sections C O f :=
    ⟨ml,mr,fun y => weakRangeOfClosure C O (dl y),fun x => weakRangeOfClosure C O (dr x)⟩
  have D := (nestedClosure_iff C O R).mp joint
  exact ⟨presented_product_iff C O P R F D,presented_continuous C O P R F D⟩

theorem conditional (F : WeakObservations.Sections C O f)
    (D : WeakObservations.JointReadings R (topology C O)) {c : K} {a b : E}
    (positive : R.read c a ≠ G.bottom) (candidate : S) :
    ProductRep (sourceCut C (R.read c a)) (sourceCut C (R.read (R.after c a positive) b))
      (sourceCut C candidate) ↔ candidate = R.read c (B.meet a b) := by
  exact (presented_product_iff C O P R F D _ _ _).trans
    ⟨fun h => h.trans (R.meetRead c a b positive).symm,
     fun h => h.trans (R.meetRead c a b positive)⟩

end Edition.WeakObservations

#print axioms Edition.WeakObservations.hullSections
#print axioms Edition.WeakObservations.hullJoint
#print axioms Edition.WeakObservations.presented_product_iff
#print axioms Edition.WeakObservations.presented_continuous
#print axioms Edition.WeakObservations.determination_from_closure
#print axioms Edition.WeakObservations.conditional
