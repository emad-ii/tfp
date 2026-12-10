import Edition.ArithmeticProduct
import Edition.CalibratedContinuity
set_option genInjectivity false

namespace Edition.WeakObservations
open Probability OperationalContinuity OperationalProduct
open OperationalJoin (OrderLaws PartialLaws Box)
open OperationalReadout (Events Raw)
universe u v w t
variable {X : Type u} {Y : Type v}

/-- An open neighborhood of a point cannot miss all observations. -/
def Adherent (N : Space X) (seen : X → Prop) (x : X) : Prop :=
  ∀ U, N.near x U → DN (∃ p, seen p ∧ U p)

theorem adherent_iff_no_disjoint_neighborhood (N : Space X) (seen : X → Prop) (x : X) :
    Adherent N seen x ↔ ¬ ∃ U, N.near x U ∧ ∀ p, seen p → ¬ U p := by
  constructor
  · rintro h ⟨U,n,miss⟩
    exact h U n (fun ⟨p,d,u⟩ => miss p d u)
  · intro h U n missed
    exact h ⟨U,n,fun p d u => missed ⟨p,d,u⟩⟩

def WeakRange (D : Scale X) (C : DenseScale Y) (f : X → Y) : Prop :=
  ∀ {a b}, C.le (f D.bottom) a → C.lt a b → C.le b (f D.top) →
    DN (∃ z, C.lt a (f z) ∧ C.lt (f z) b)

theorem lowerProbe (D : Scale X) (C : DenseScale Y) {f : X → Y}
    (mon : Monotone D C f) (hit : WeakRange D C f)
    {x lo} (strict : C.lt lo (f x)) : DN (∃ a, BelowAt D x a ∧ C.lt lo (f a)) := by
  obtain ⟨m,lm,mx⟩ := C.between strict
  rcases C.locate lm (f D.bottom) with floor | floor
  · exact dnPure ⟨_,Or.inl rfl,floor⟩
  · apply dnBind (hit (C.weak floor) mx (mon (D.greatest x)))
    rintro ⟨a,ma,ax⟩
    exact dnBind (dnReflect D C mon ax) (fun side => dnPure ⟨a,Or.inr side,C.ltLe lm (C.weak ma)⟩)

theorem upperProbe (D : Scale X) (C : DenseScale Y) {f : X → Y}
    (mon : Monotone D C f) (hit : WeakRange D C f)
    {x hi} (strict : C.lt (f x) hi) : DN (∃ b, AboveAt D x b ∧ C.lt (f b) hi) := by
  obtain ⟨m,xm,mh⟩ := C.between strict
  rcases C.locate mh (f D.top) with ceil | ceil
  · apply dnBind (hit (mon (D.least x)) xm (C.weak ceil))
    rintro ⟨b,xb,bm⟩
    exact dnBind (dnReflect D C mon xb) (fun side => dnPure ⟨b,Or.inr side,C.leLt (C.weak bm) mh⟩)
  · exact dnPure ⟨_,Or.inl rfl,ceil⟩

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)

/-- Each range query is doubly negated separately. No uniform selection. -/
structure Sections (f : S → S → S) : Prop where
  leftMono : ∀ y, Monotone (interval C O) (denseInterval C O) (fun x => f x y)
  rightMono : ∀ x, Monotone (interval C O) (denseInterval C O) (f x)
  leftRange : ∀ y, WeakRange (interval C O) (denseInterval C O) (fun x => f x y)
  rightRange : ∀ x, WeakRange (interval C O) (denseInterval C O) (f x)

theorem localOfSections {f : S → S → S} (F : Sections C O f) :
    Local (product (topology C O) (topology C O)) (topology C O) (fun p => f p.1 p.2) := by
  apply raysGiveLocal
  rintro ⟨x,y⟩ ray h
  cases ray with
  | above lo =>
    apply dnBind (lowerProbe _ _ (F.leftMono y) (F.leftRange y) h)
    rintro ⟨a,ax,la⟩
    apply dnBind (lowerProbe _ _ (F.rightMono a) (F.rightRange a) la)
    rintro ⟨b,by',lb⟩
    exact dnPure ⟨_,_,closedAboveNear _ ax,closedAboveNear _ by',fun p q ap bq =>
      O.lt_le (O.lt_le lb (F.rightMono a bq)) (F.leftMono q ap)⟩
  | below hi =>
    apply dnBind (upperProbe _ _ (F.leftMono y) (F.leftRange y) h)
    rintro ⟨a,xa,ah⟩
    apply dnBind (upperProbe _ _ (F.rightMono a) (F.rightRange a) ah)
    rintro ⟨b,yb,bh⟩
    exact dnPure ⟨_,_,closedBelowNear _ xa,closedBelowNear _ yb,fun p q pa qb =>
      O.le_lt (F.leftMono q pa) (O.le_lt (F.rightMono a qb) bh)⟩

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

def JointReadings (N : Space S) : Prop :=
  ∀ z x y r, G.join x y r → ∀ U V W, N.near z U → N.near x V → N.near y W →
    DN (∃ z' x' y', measured R z' x' y' ∧ U z' ∧ V x' ∧ W y')

theorem positiveAdherent (N : Space S) (D : JointReadings R N) (z : S) :
    Adherent N (fun i => ∃ c a, R.read c a ≠ G.bottom ∧ i = R.read c a) z := by
  intro U near
  apply dnBind (D z _ _ _ (G.step 0 0 (Nat.zero_lt_succ 0)) U _ _ near (N.whole _) (N.whole _))
  rintro ⟨i,_,_,⟨c,a,_,_,ha,_,eq,_,_⟩,iu,_,_⟩
  exact dnPure ⟨i,⟨c,a,ha,eq⟩,iu⟩

theorem jointAdherent (N : Space S) (D : JointReadings R N) (p : S × JoinPoint G) :
    Adherent (product N (joinSpace G N)) (OperationalReadout.observed R) p := by
  rcases p with ⟨z,t⟩
  rintro U ⟨V,W,v,⟨A,⟨L,H,l,h,rect⟩,lift⟩,contains⟩
  apply dnBind (D z t.left t.right t.result t.valid V L H v l h)
  rintro ⟨_,_,_,⟨c,a,b,d,ha,dis,rfl,rfl,rfl⟩,cv,cl,ch⟩
  let k := R.after c a ha
  let j : JoinPoint G := ⟨R.read k b,R.read k d,R.read k (B.union b d),R.disjointRead k b d dis⟩
  exact dnPure ⟨(R.read c a,j),⟨c,a,b,d,ha,dis,rfl,rfl,rfl,rfl⟩,
    contains _ _ cv (lift j (rect _ _ cl ch))⟩

theorem equalAt {X : Type t} (N : Space X) {seen : X → Prop} {g h : X → S}
    (lg : Local N (topology C O) g) (lh : Local N (topology C O) h)
    (agree : ∀ p, seen p → g p = h p) {x : X} (ad : Adherent N seen x) : g x = h x := by
  have exclude (s t : X → S) (hs : Local N (topology C O) s) (ht : Local N (topology C O) t)
      (eq : ∀ p, seen p → s p = t p) : ¬ C.lt (s x) (t x) := by
    intro gap
    obtain ⟨U,V,u,v,dis⟩ := separatedRays C O gap
    apply hs x U u
    intro su
    apply ht x V v
    intro tv
    apply ad _ (N.inter su tv)
    rintro ⟨p,sp,up,vp⟩
    exact dis _ (eq p sp ▸ up) vp
  exact C.antisymm (C.closedOrder (exclude h g lh lg (fun p s => (agree p s).symm)))
    (C.closedOrder (exclude g h lg lh agree))

theorem rightUnit (F : Sections C O f) (D : JointReadings R (topology C O)) (x : S) :
    f x G.top = x := by
  have ident : Local (topology C O) (topology C O) id := fun _ _ n => dnPure n
  apply equalAt C O _ (g := fun s => f s G.top) (h := id)
    (localComp (localPair ident (localConst _ _ G.top)) (localOfSections C O F)) ident _
    (positiveAdherent R _ D x)
  rintro _ ⟨c,a,ha,rfl⟩
  exact OperationalReadout.unitAtReading R c a ha

variable (J : PartialLaws C)
include J

/-- Stable graph extension at a single adherent point. Domain discovery uses
the checked rational overflow exclusion, then tests the actual result. -/
theorem graphAt {X : Type t} (N : Space X) {seen : X → Prop} {a b c : X → S}
    (ca : Local N (topology C O) a) (cb : Local N (topology C O) b)
    (cc : Local N (topology C O) c) (fit : ∀ p, seen p → G.join (a p) (b p) (c p))
    {x : X} (ad : Adherent N seen x) : G.join (a x) (b x) (c x) := by
  obtain ⟨z,atZ⟩ := OperationalJoin.domain_of_dn_adherent C O J (a x) (b x) (by
    intro U V u v
    apply dnBind (ca x U (boxNear C O u))
    intro ua
    apply dnBind (cb x V (boxNear C O v))
    intro vb
    apply dnBind (ad _ (N.inter ua vb))
    rintro ⟨p,h,pa,pb⟩
    exact dnPure ⟨a p,b p,pa,pb,c p,fit p h⟩)
  have impossible {P Q : S → Prop} (bp : Box C z P) (bq : Box C (c x) Q)
      (disj : ∀ i, P i → Q i → False) : False := by
    obtain ⟨U,V,bu,bv,graph⟩ := J.continuous atZ P bp
    apply ca x U (boxNear C O bu)
    intro ua
    apply cb x V (boxNear C O bv)
    intro vb
    apply cc x Q (boxNear C O bq)
    intro qc
    apply ad _ (N.inter ua (N.inter vb qc))
    rintro ⟨p,h,s,t,k⟩
    exact disj _ (graph _ _ _ s t (fit p h)) k
  have eq : z = c x := C.antisymm (C.closedOrder (by
    intro h
    obtain ⟨_,_,_,lo,hi⟩ := C.between h
    exact impossible (.low _ hi) (.high _ lo) (fun _ a b => C.incompatible a (C.weak b))))
    (C.closedOrder (by
      intro h
      obtain ⟨_,_,_,lo,hi⟩ := C.between h
      exact impossible (.high _ lo) (.low _ hi) (fun _ a b => C.incompatible a (C.weak b))))
  exact eq ▸ atZ

theorem distributes (F : Sections C O f) (D : JointReadings R (topology C O)) (z : S)
    {x y r : S} (h : G.join x y r) : G.join (f z x) (f z y) (f z r) := by
  let t : S × JoinPoint G := (z,⟨x,y,r,h⟩)
  have ctrl := localOfSections C O F
  have first := localFst (topology C O) (joinSpace G (topology C O))
  have left := localComp (localPair first (panelCoordinates C O).1) ctrl
  have right := localComp (localPair first (panelCoordinates C O).2) ctrl
  have res := localComp (localPair first (panelResult C O J)) ctrl
  apply graphAt C O J (panels C O) left right res _ (jointAdherent R _ D t)
  rintro p ⟨c,a,b,d,ha,dis,first,left,right,result⟩
  change G.join (f p.1 p.2.left) (f p.1 p.2.right) (f p.1 p.2.result)
  rw [first,left,right,result]
  exact (OperationalReadout.distributionAtReading R c a b d ha dis).2

theorem table (F : Sections C O f) (D : JointReadings R (topology C O)) :
    RationalProducts G f :=
  RationalSection.table C O J f (rightUnit C O R F D) (distributes C O R J F D)

theorem continuous (F : Sections C O f) (D : JointReadings R (topology C O)) :
    Continuous (product (topology C O) (topology C O)).toNeighborhoods
      (topology C O).toNeighborhoods (fun p => f p.1 p.2) := by
  have mono : CalibratedContinuity.MonotonePair C f :=
    fun {a b c d} ac bd => C.trans (F.leftMono b ac) (F.rightMono c bd)
  have prod := table C O R J F D
  rintro ⟨x,y⟩ W ⟨L,hw,cover⟩
  obtain ⟨U,V,u,v,inside⟩ := CalibratedContinuity.positive_continuity C O f mono prod x y (windowBox C O L hw)
  exact ⟨U,V,boxNear C O u,boxNear C O v,fun a b ha hb => cover _ (inside a b ha hb)⟩

omit J in
/-- Generalized arithmetic closure. Only the two monotonicities and the
negative local consequence of weak range control enter the approximation. -/
theorem realizedProduct (F : Sections C O f) (prod : RationalProducts G f) (x y : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C (f x y)) := by
  intro k v hv
  refine (sourceCut_upperBound C (f x y) k v hv).trans ?_
  have bounded (d i e j : Nat) (hi : i ≤ d+1) (hj : j ≤ e+1) : i*j ≤ row d e + 1 := by
    rw [row_den]
    exact Nat.mul_le_mul hi hj
  constructor
  · intro bound d i e j hx hy
    have small : C.le (G.mark (row d e) (i*j)) (G.mark k v) := by
      rw [← prod d i e j hx.1 hy.1]
      exact C.trans (F.leftMono _ hx.2) (C.trans (F.rightMono x hy.2) bound)
    exact row_den d e ▸ (C.markedOrder _ _ _ _ (bounded _ _ _ _ hx.1 hy.1) hv).mp small
  · intro major
    apply C.closedOrder
    intro violation
    apply localOfSections C O F (x,y) _ (rayNear (core C O) (.above (G.mark k v)) _ violation)
    rintro ⟨U,V,nu,nv,inside⟩
    obtain ⟨d,i,hx,ui⟩ := lowerInNeighborhood C O nu
    obtain ⟨e,j,hy,vj⟩ := lowerInNeighborhood C O nv
    have bad := inside _ _ ui vj
    change C.lt (G.mark k v) (f (G.mark d i) (G.mark e j)) at bad
    rw [prod d i e j hx.1 hy.1] at bad
    exact C.incompatible bad ((C.markedOrder _ _ _ _ (bounded _ _ _ _ hx.1 hy.1) hv).mpr
      ((row_den d e).symm ▸ major d i e j hx hy))

theorem product_iff (F : Sections C O f) (D : JointReadings R (topology C O)) (x y z : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔ z = f x y := by
  have actual := realizedProduct C O F (table C O R J F D) x y
  constructor
  · intro rival
    have same := (coordinateDetermined C (f x y) (sourceCut C z)).mpr (fun k v hk =>
      ((rival k v hk).trans (actual k v hk).symm).trans (sourceCut_upperBound C _ k v hk))
    exact C.antisymm ((sourceCut_order C _ _).mp same.2) ((sourceCut_order C _ _).mp same.1)
  · rintro rfl
    exact actual

end Edition.WeakObservations

#print axioms Edition.WeakObservations.Adherent
#print axioms Edition.WeakObservations.adherent_iff_no_disjoint_neighborhood
#print axioms Edition.WeakObservations.WeakRange
#print axioms Edition.WeakObservations.lowerProbe
#print axioms Edition.WeakObservations.upperProbe
#print axioms Edition.WeakObservations.Sections
#print axioms Edition.WeakObservations.localOfSections
#print axioms Edition.WeakObservations.JointReadings
#print axioms Edition.WeakObservations.positiveAdherent
#print axioms Edition.WeakObservations.jointAdherent
#print axioms Edition.WeakObservations.equalAt
#print axioms Edition.WeakObservations.rightUnit
#print axioms Edition.WeakObservations.graphAt
#print axioms Edition.WeakObservations.distributes
#print axioms Edition.WeakObservations.table
#print axioms Edition.WeakObservations.continuous
#print axioms Edition.WeakObservations.realizedProduct
#print axioms Edition.WeakObservations.product_iff
