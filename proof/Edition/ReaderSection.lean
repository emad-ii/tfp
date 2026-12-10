import Edition.OrderRaySpace
import Edition.OperationalJoin
set_option genInjectivity false

namespace Edition.OperationalProduct
open Edition.Probability
open Edition.OperationalJoin (OrderLaws PartialLaws Box)
open Edition.OperationalContinuity
open Edition.OperationalReadout (Events Raw)

universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)

def core : OrderCore S where
  le := C.le
  lt := C.lt
  closed := C.closedOrder
  incompatible := C.incompatible
  weak := C.weak
  ltLe := O.lt_le
  leLt := O.le_lt

def interval : Scale S where
  toOrderCore := core C O
  bottom := G.bottom
  top := G.top
  least := C.bottom_le
  greatest := pointBelowTop C

def denseInterval : DenseScale S where
  toOrderCore := core C O
  between := by
    intro a b h
    obtain ⟨d,n,_,l,r⟩ := C.between h
    exact ⟨G.mark d n,l,r⟩
  locate := by
    intro a b ab x
    obtain ⟨d,n,hn,an,nb⟩ := C.between ab
    obtain ⟨e,m,hm,nm,mb⟩ := C.between nb
    have gap : n*(e+1) < m*(d+1) := Nat.lt_of_not_ge (fun le =>
      C.incompatible nm ((C.markedOrder _ _ _ _ hm hn).mpr le))
    rcases C.locate x d n e m hn hm gap with nx | xm
    · exact Or.inl (O.lt_le an nx)
    · exact Or.inr (O.lt_le xm (C.weak mb))

abbrev topology := orderSpace (core C O)

theorem boxNear {x U} (box : Box C x U) : (topology C O).near x U := by
  induction box with
  | whole => exact (topology C O).whole _
  | low a h => exact rayNear _ (.above a) _ h
  | high a h => exact rayNear _ (.below a) _ h
  | meet _ _ h k => exact (topology C O).inter h k

theorem windowBox {x : S} (L : List (Ray S)) (h : window (core C O) L x) :
    Box C x (window (core C O) L) := by
  induction L with
  | nil => exact .whole
  | cons r l ih =>
    cases r with
    | above a => exact .meet (.low a h.1) (ih h.2)
    | below b => exact .meet (.high b h.1) (ih h.2)

theorem markDense : Dense (topology C O)
    (fun x => ∃ d n, n ≤ d+1 ∧ x = G.mark d n) := by
  rintro x U ⟨L,l,h⟩
  obtain ⟨e,k,hk,_,kx,inner⟩ := OperationalJoin.markAboveFloor C O (windowBox C O L l)
    0 0 (Nat.zero_le _) ((G.first 0).symm ▸ C.bottom_le x)
  exact ⟨_,⟨e,k,hk,rfl⟩,h _ (inner _ (C.refl _) kx)⟩

theorem joinResultContinuous (J : PartialLaws C) :
    Continuous (joinSpace G (topology C O)).toNeighborhoods (topology C O).toNeighborhoods
      (fun t => t.result) := by
  rintro t U ⟨L,l,h⟩
  obtain ⟨V,W,v,w,uses⟩ := J.continuous t.valid _ (windowBox C O L l)
  exact ⟨(fun p => V p.1 ∧ W p.2),⟨V,W,boxNear C O v,boxNear C O w,fun _ _ hv hw => ⟨hv,hw⟩⟩,
    fun a k => h _ (uses _ _ _ k.1 k.2 a.valid)⟩

theorem separatedRays {a b : S} (ab : C.lt a b) :
    ∃ U V, (topology C O).near a U ∧ (topology C O).near b V ∧ ∀ y, U y → V y → False := by
  obtain ⟨d,i,_,l,r⟩ := C.between ab
  exact ⟨_,_,rayNear (core C O) (.below (G.mark d i)) a l,rayNear (core C O) (.above (G.mark d i)) b r,
    fun _ u v => C.incompatible u (C.weak v)⟩

/-- The four operational section conditions, all on the original order and marks. -/
structure Sections (f : S → S → S) : Prop where
  leftMono : ∀ y, Monotone (interval C O) (denseInterval C O) (fun x => f x y)
  rightMono : ∀ x, Monotone (interval C O) (denseInterval C O) (f x)
  leftRange : ∀ y, DenseRangeBetween (interval C O) (denseInterval C O) (fun x => f x y)
  rightRange : ∀ x, DenseRangeBetween (interval C O) (denseInterval C O) (f x)

theorem sectionsLocal {f : S → S → S} (F : Sections C O f) :
    Local (product (topology C O) (topology C O)) (topology C O) (fun p => f p.1 p.2) :=
  operationLocal (interval C O) (denseInterval C O) f F.leftMono F.rightMono F.leftRange F.rightRange

theorem opOf {X : Type v} {T : Space X} {f : S → S → S} (F : Sections C O f)
    {a b : X → S} (ha : Local T (topology C O) a) (hb : Local T (topology C O) b) :
    Local T (topology C O) (fun t => f (a t) (b t)) :=
  localComp (localPair ha hb) (sectionsLocal C O F)

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

theorem rightUnit (F : Sections C O f) (D : JointReadings R (topology C O)) (x : S) :
    f x G.top = x := by
  apply extendTight (lt := C.lt) (fun h k => C.antisymm (C.closedOrder k) (C.closedOrder h))
    (separatedRays C O) (positiveDense R _ D)
    (opOf C O F (a := id) (fun _ _ n => dnPure n) (localConst _ _ G.top)) (g := id)
    (fun _ _ n => dnPure n) _ x
  rintro _ ⟨c,a,ha,rfl⟩
  exact OperationalReadout.unitAtReading R c a ha

abbrev panels := product (topology C O) (joinSpace G (topology C O))

theorem panelCoordinates :
    Local (panels C O) (topology C O) (fun t => t.2.left) ∧
    Local (panels C O) (topology C O) (fun t => t.2.right) := by
  have pair : Local (panels C O) (product (topology C O) (topology C O))
      (fun t => (t.2.left,t.2.right)) := localComp (localSnd (topology C O) (joinSpace G (topology C O)))
    (localInduced (fun t : JoinPoint G => (t.left,t.right)) (product (topology C O) (topology C O)))
  exact ⟨localComp (g := Prod.fst) pair (localFst _ _),localComp (g := Prod.snd) pair (localSnd _ _)⟩

theorem panelResult (J : PartialLaws C) :
    Local (panels C O) (topology C O) (fun t => t.2.result) :=
  localComp (localSnd _ _) (ofContinuous (joinResultContinuous C O J))

theorem reflectedInputsLocal (J : PartialLaws C) (F : Sections C O f) :
    Local (panels C O) (topology C O) (fun t => f t.1 t.2.left) ∧
    Local (panels C O) (topology C O) (fun t => f t.1 t.2.right) ∧
    Local (panels C O) (topology C O) (fun t => f t.1 t.2.result) :=
  ⟨opOf C O F (localFst _ _) (panelCoordinates C O).1,
   opOf C O F (localFst _ _) (panelCoordinates C O).2,opOf C O F (localFst _ _) (panelResult C O J)⟩

end Edition.OperationalProduct
