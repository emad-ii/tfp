import Edition.PresentedJoin
import Edition.ContinuousSum
import Edition.DeterminedHistory
set_option genInjectivity false

namespace Edition.PresentedJoin
open Probability
open OperationalJoin (Domain Box OrderLaws PartialLaws Fits SumRep markAboveFloor)
open OperationalProduct
open OperationalReadout (Events Raw)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)

theorem toBox {x : S} {U : S → Prop} (h : Box C x U) : Box (hullOrder C P) x U := by
  induction h with
  | whole => exact .whole
  | low a h => exact .low a h
  | high b h => exact .high b h
  | meet _ _ a b => exact .meet a b

theorem fromBox {x : S} {U : S → Prop} (h : Box (hullOrder C P) x U) : Box C x U := by
  induction h with
  | whole => exact .whole
  | low a h => exact .low a h
  | high b h => exact .high b h
  | meet _ _ a b => exact .meet a b

include O in
theorem hullPartial : PartialLaws (hullOrder C P) where
  down := by
    rintro x y a b ⟨_,nn,_⟩ ax by'
    exact ⟨_,fun n => nn (fun h => n (P.down h ax by')),rfl⟩
  closed x y h := hullClosed C P x y (fun U V u v => h U V (toBox C P u) (toBox C P v))
  continuous := by
    intro x y z h W box
    obtain ⟨U,V,u,v,inner⟩ := ContinuousSum.continuous_sum C O
      (hullSum C O P h) W (fromBox C P box)
    exact ⟨U,V,toBox C P u,toBox C P v,fun a b c ua vb q => inner a b c ua vb (hullSum C O P q)⟩
  cap := by
    rintro d i j hi hj ⟨_,nn,_⟩
    exact Nat.le_of_not_gt (fun bad => nn (fun h => Nat.not_lt_of_ge (P.cap hi hj h) bad))
  insert := fun h => toHull C P (P.insert h)

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)
def liftedReader : Raw (K := K) B (hull C P).bottom (hull C P).top (hull C P).join f where
  read := R.read
  topRead := R.topRead
  after := R.after
  meetRead := R.meetRead
  disjointRead := fun c a b h => toHull C P (R.disjointRead c a b h)

theorem liftedSections (F : Sections C O f) :
    Sections (hullOrder C P) (hullLaws C O P) f :=
  ⟨F.leftMono,F.rightMono,F.leftRange,F.rightRange⟩

/-- Rational neighborhoods of a fitting pair contain actual original-domain
rational pairs. This yields *positive* joint observation witnesses in the
hull from the tagged positive observations on the original domain. -/
theorem liftedDensity (D : JointReadings R (topology C O)) :
    JointReadings (liftedReader C P R) (topology (hullOrder C P) (hullLaws C O P)) := by
  rintro z x y r graph U V W nu ⟨L,l,coverL⟩ ⟨H,h,coverH⟩
  have fits := (fits_iff_not_outside C O P x y).mpr graph.1
  have bot (s : S) : C.le (G.mark 0 0) s := (G.first 0).symm ▸ C.bottom_le s
  obtain ⟨di,i,hi,_,ix,lin⟩ := markAboveFloor C O (windowBox C O L l) 0 0 (Nat.zero_le _) (bot x)
  obtain ⟨dj,j,hj,_,jy,hin⟩ := markAboveFloor C O (windowBox C O H h) 0 0 (Nat.zero_le _) (bot y)
  obtain ⟨d,k,m,hk,hm,ek,em⟩ := commonDenom C di i dj j hi hj
  have fit := fits d k m ⟨hk,ek.symm ▸ ix⟩ ⟨hm,em.symm ▸ jy⟩
  have lk : window (core C O) L (G.mark d k) := ek.symm ▸ lin _ (C.refl _) ix
  have hm' : window (core C O) H (G.mark d m) := em.symm ▸ hin _ (C.refl _) jy
  obtain ⟨z',x',y',meas,uz,lx,hy⟩ := D z _ _ _ (P.insert fit) U
    (window (core C O) L) (window (core C O) H) nu
    ⟨L,lk,fun _ a => a⟩ ⟨H,hm',fun _ a => a⟩
  exact ⟨z',x',y',meas,uz,coverL _ lx,coverH _ hy⟩

include P in
/-- Original operational data with the open-complement reading of closedness.
The only arithmetic in the observation predicate is multiplication and order
of naturals at lower rational probes of the same two factors. -/
theorem product_iff (F : Sections C O f) (D : JointReadings R (topology C O)) (x y z : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔ z = f x y :=
  DeterminedHistory.product (hullOrder C P) (hullLaws C O P) (hullPartial C O P)
    (liftedReader C P R) (liftedSections C O P F) (liftedDensity C O P R D) x y z

include P in
theorem continuous (F : Sections C O f) (D : JointReadings R (topology C O)) :
    Continuous (product (topology C O) (topology C O)).toNeighborhoods (topology C O).toNeighborhoods
      (fun p => f p.1 p.2) :=
  CalibratedContinuity.actual_continuity (hullOrder C P) (hullLaws C O P) (hullPartial C O P)
    (liftedReader C P R) (liftedSections C O P F) (liftedDensity C O P R D)

end Edition.PresentedJoin
#print axioms Edition.PresentedJoin.hullPartial
#print axioms Edition.PresentedJoin.liftedDensity
#print axioms Edition.PresentedJoin.product_iff
#print axioms Edition.PresentedJoin.continuous
