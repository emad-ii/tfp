import Edition.ReaderSection
set_option genInjectivity false

namespace Edition.OperationalProduct
open Probability
open OperationalContinuity (DN dnBind dnPure)
open OperationalJoin (OrderLaws PartialLaws Box)
open OperationalReadout (Events Raw)
universe u v w t
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)

include J

/-- Direct transport of the *same* graph along local maps. The input domain
is recovered from two strict rational overflow probes. Once membership is
obtained, relative continuity at the actual output distinguishes every rival. -/
theorem graphFromObservations {X : Type v} (N : Space X) {seen : X → Prop}
    (dense : Dense N seen) {a b c : X → S}
    (ca : Local N (topology C O) a) (cb : Local N (topology C O) b)
    (cc : Local N (topology C O) c)
    (fit : ∀ p, seen p → G.join (a p) (b p) (c p)) (x : X) :
    G.join (a x) (b x) (c x) := by
  have domain := OperationalJoin.domain_of_dn_adherent C O J (a x) (b x) (by
    intro U V bu bv
    apply dnBind (ca x U (boxNear C O bu))
    intro u
    apply dnBind (cb x V (boxNear C O bv))
    intro v
    obtain ⟨p,s,au,bv⟩ := dense x _ (N.inter u v)
    exact dnPure ⟨a p,b p,au,bv,c p,fit p s⟩)
  obtain ⟨z,atZ⟩ := domain
  have impossible {P Q : S → Prop} (bp : Box C z P) (bq : Box C (c x) Q)
      (disj : ∀ i, P i → Q i → False) : False := by
    obtain ⟨U,V,bu,bv,graph⟩ := J.continuous atZ P bp
    apply ca x U (boxNear C O bu)
    intro ua
    apply cb x V (boxNear C O bv)
    intro vb
    apply cc x Q (boxNear C O bq)
    intro qc
    obtain ⟨p,h,s,t,k⟩ := dense x _ (N.inter ua (N.inter vb qc))
    exact disj _ (graph _ _ _ s t (fit p h)) k
  have eq : z = c x := C.antisymm (C.closedOrder (by
    intro h
    obtain ⟨d,n,_,lo,hi⟩ := C.between h
    exact impossible (.low _ hi) (.high _ lo) (fun _ a b => C.incompatible a (C.weak b))))
    (C.closedOrder (by
      intro h
      obtain ⟨d,n,_,lo,hi⟩ := C.between h
      exact impossible (.high _ lo) (.low _ hi) (fun _ a b => C.incompatible a (C.weak b))))
  exact eq ▸ atZ

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

theorem distributes (F : Sections C O f) (D : JointReadings R (topology C O)) (z : S)
    {x y r : S} (h : G.join x y r) : G.join (f z x) (f z y) (f z r) := by
  let t : S × JoinPoint G := (z,⟨x,y,r,h⟩)
  let controls := reflectedInputsLocal C O J F
  apply graphFromObservations C O J (panels C O) (jointDense R _ D)
    controls.1 controls.2.1 controls.2.2 _ t
  rintro p ⟨c,a,b,d,ha,dis,first,left,right,out⟩
  change G.join (f p.1 p.2.left) (f p.1 p.2.right) (f p.1 p.2.result)
  rw [first,left,right,out]
  exact (OperationalReadout.distributionAtReading R c a b d ha dis).2

/-- Equality of calibrated lower-cut observations of the three transformed
readings, derived from the source observations on the admissible domain. -/
theorem measuredSectionSum (F : Sections C O f) (D : JointReadings R (topology C O))
    (z : S) {x y r : S} (h : G.join x y r) :
    OperationalJoin.SumRep (sourceCut C (f z x)) (sourceCut C (f z y)) (sourceCut C (f z r)) :=
  OperationalJoin.graph_sum C O J (distributes C O J R F D z h)

end Edition.OperationalProduct
#print axioms Edition.OperationalProduct.rightUnit
#print axioms Edition.OperationalProduct.distributes
#print axioms Edition.OperationalProduct.measuredSectionSum
