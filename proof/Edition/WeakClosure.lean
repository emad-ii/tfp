import Edition.WeakObservations
set_option genInjectivity false

namespace Edition.WeakObservations
open Probability OperationalProduct OperationalContinuity
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
universe u v w
variable {X : Type u} {Y : Type v}

/-- Neighborhoods have open refinements containing the center. -/
def OpenBasis (N : Space X) : Prop :=
  ∀ x U, N.near x U → ∃ V, V x ∧ (∀ p, V p → N.near p V) ∧ ∀ p, V p → U p

theorem orderBasis (C : OrderCore X) : OpenBasis (orderSpace C) := by
  rintro x U ⟨L,l,cover⟩
  exact ⟨window C L,l,fun _ member => ⟨L,member,fun _ m => m⟩,cover⟩

theorem productBasis {N : Space X} {M : Space Y} (n : OpenBasis N) (m : OpenBasis M) :
    OpenBasis (product N M) := by
  rintro ⟨x,y⟩ U ⟨V,W,v,w,cover⟩
  obtain ⟨A,ax,oa,av⟩ := n _ _ v
  obtain ⟨B,by',ob,bw⟩ := m _ _ w
  exact ⟨fun p => A p.1 ∧ B p.2,⟨ax,by'⟩,
    fun p h => ⟨A,B,oa _ h.1,ob _ h.2,fun _ _ a b => ⟨a,b⟩⟩,
    fun p h => cover _ _ (av _ h.1) (bw _ h.2)⟩

theorem inducedBasis (g : X → Y) {M : Space Y} (basis : OpenBasis M) :
    OpenBasis (induced g M) := by
  rintro x U ⟨V,v,cover⟩
  obtain ⟨A,ax,op,sub⟩ := basis _ _ v
  exact ⟨fun t => A (g t),ax,fun t h => ⟨A,op _ h,fun _ m => m⟩,fun t h => cover _ (sub _ h)⟩

/-- The intersection of closed supersets presented directly as complements
of open predicates. Membership in the complement is ordinary negation. -/
def ComplementClosure (N : Space X) (seen : X → Prop) (x : X) : Prop :=
  ∀ U, (∀ p, U p → N.near p U) → (∀ p, seen p → ¬ U p) → ¬ U x

theorem complementClosure_iff {N : Space X} (basis : OpenBasis N) (seen : X → Prop) (x : X) :
    ComplementClosure N seen x ↔ Adherent N seen x := by
  constructor
  · intro clo U near missed
    obtain ⟨V,vx,op,sub⟩ := basis _ _ near
    exact clo V op (fun p s inside => missed ⟨p,s,sub _ inside⟩) vx
  · intro hit U op excluded inside
    exact hit U (op _ inside) (fun ⟨p,s,u⟩ => excluded p s u)

/-- Negative closed-container semantics: membership is stable and absence
has a doubly-negated complement neighborhood. -/
def NegativeClosed (N : Space X) (K : X → Prop) : Prop :=
  (∀ x, DN (K x) → K x) ∧ (∀ x, ¬ K x → DN (N.near x (fun p => ¬ K p)))

def NegativeClosure (N : Space X) (seen : X → Prop) (x : X) : Prop :=
  ∀ K, NegativeClosed N K → (∀ p, seen p → K p) → K x

theorem negativeClosure_iff {N : Space X} (basis : OpenBasis N) (seen : X → Prop) (x : X) :
    NegativeClosure N seen x ↔ Adherent N seen x := by
  constructor
  · intro clo U xu missed
    obtain ⟨V,vx,openV,vu⟩ := basis _ _ xu
    let K := fun p => ¬ V p
    have closedK : NegativeClosed N K := by
      constructor
      · exact fun p nn vp => nn (fun np => np vp)
      · intro p outside
        apply dnBind outside
        intro vp
        exact dnPure (N.weaken (openV _ vp) (fun q vq notV => notV vq))
    exact clo K closedK (fun p s vp => missed ⟨p,s,vu _ vp⟩) vx
  · intro hit K closedK contains
    apply closedK.1
    intro noK
    apply closedK.2 _ noK
    intro around
    apply hit _ around
    rintro ⟨p,sp,nkp⟩
    exact nkp (contains _ sp)

/-- Literal local counterpart of the tagged class IsClosed: its Boolean
complement predicate has an ordinary positive neighborhood at each member. -/
def LiteralClosed (N : Space X) (K : X → Prop) : Prop :=
  ∀ x, ¬ K x → N.near x (fun p => ¬ K p)

def LiteralClosure (N : Space X) (seen : X → Prop) (x : X) : Prop :=
  ∀ K, LiteralClosed N K → (∀ p, seen p → K p) → K x

/-- An individually witnessed refinement on which double negation is
open suffices. No stability of every predicate of the ambient space. -/
def DoubleNegationOpenBasis (N : Space X) : Prop :=
  ∀ x U, N.near x U → ∃ V : X → Prop, V x ∧ (∀ p, V p → U p) ∧
    ∀ p, DN (V p) → N.near p (fun q => DN (V q))

theorem literalClosure_to_hits {N : Space X} (basis : DoubleNegationOpenBasis N)
    (seen : X → Prop) (x : X) (clo : LiteralClosure N seen x) : Adherent N seen x := by
  intro U near missed
  obtain ⟨V,vx,sub,regular⟩ := basis _ _ near
  exact clo (fun p => ¬ V p) regular (fun p s vp => missed ⟨p,s,sub _ vp⟩) vx

theorem hits_to_stable_closed {N : Space X} {seen : X → Prop} {x : X}
    (hit : Adherent N seen x) (K : X → Prop) (closed : LiteralClosed N K)
    (stable : DN (K x) → K x) (sub : ∀ p, seen p → K p) : K x :=
  stable (fun outside => hit _ (closed _ outside) (fun ⟨_,s,k⟩ => k (sub _ s)))

/-- The separate literal-container adapter exposes the exact local
separator required if a different closed-set predicate is supplied. -/
theorem adherentOfClosedContainers (N : Space X) (closed : (X → Prop) → Prop)
    (seen : X → Prop) (x : X)
    (cl : ∀ K, closed K → (∀ p, seen p → K p) → K x)
    (separators : ∀ U, N.near x U → ∃ K, closed K ∧ ¬ K x ∧ ∀ p, ¬ U p → K p) :
    Adherent N seen x := by
  intro U near missed
  obtain ⟨K,k,nx,separate⟩ := separators _ near
  exact nx (cl _ k (fun p d => separate _ (fun u => missed ⟨p,d,u⟩)))

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)

/-- The original section is presented as a map into a specified closed range
interval. Its endpoints may be different from the domain endpoints. -/
def ClosureRange (g : S → S) : Prop :=
  ∃ l h, (∀ x, C.le l (g x) ∧ C.le (g x) h) ∧
    ∀ p : {s // C.le l s ∧ C.le s h},
      ComplementClosure (induced Subtype.val (topology C O)) (fun q => ∃ x, q.val = g x) p

theorem weakRangeOfClosure {g : S → S} (cl : ClosureRange C O g) :
    WeakRange (interval C O) (denseInterval C O) g := by
  obtain ⟨l,h,within,clo⟩ := cl
  intro a b amin ab bmax
  obtain ⟨d,n,_,am,mb⟩ := C.between ab
  let m := G.mark d n
  let p : {s // C.le l s ∧ C.le s h} :=
    ⟨m,C.weak (O.le_lt (within G.bottom).1 (O.le_lt amin am)),
      C.weak (O.lt_le (O.lt_le mb bmax) (within G.top).2)⟩
  have hit := (complementClosure_iff (inducedBasis Subtype.val (orderBasis (core C O))) _ p).mp (clo p)
  have region : (topology C O).near m (fun t => C.lt a t ∧ C.lt t b) :=
    (topology C O).inter (rayNear (core C O) (.above a) m am) (rayNear (core C O) (.below b) m mb)
  apply dnBind (hit (fun t => C.lt a t.val ∧ C.lt t.val b) ⟨_,region,fun _ s => s⟩)
  rintro ⟨t,⟨x,e⟩,ax,xb⟩
  exact dnPure ⟨x,e ▸ ax,e ▸ xb⟩

variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

/-- Source geometry of nested tuples, with the genuine three coordinates. -/
def NestedClosure : Prop :=
  ∀ z x y r, G.join x y r →
    ComplementClosure (product (topology C O) (product (topology C O) (topology C O)))
      (fun t => measured R t.1 t.2.1 t.2.2) (z,x,y)

theorem nestedClosure_iff : NestedClosure C O R ↔ WeakObservations.JointReadings R (topology C O) := by
  have basis := orderBasis (core C O)
  constructor
  · intro cl z x y r join U V W nu nv nw
    have hit := (complementClosure_iff (productBasis basis (productBasis basis basis)) _ (z,x,y)).mp
      (cl _ _ _ _ join)
    apply dnBind (hit (fun t => U t.1 ∧ V t.2.1 ∧ W t.2.2)
      ⟨U,(fun p => V p.1 ∧ W p.2),nu,⟨V,W,nv,nw,fun _ _ v w => ⟨v,w⟩⟩,fun _ _ u vw => ⟨u,vw⟩⟩)
    rintro ⟨⟨i,j,k⟩,s,u,v,w⟩
    exact dnPure ⟨i,j,k,s,u,v,w⟩
  · intro data z x y r join
    apply (complementClosure_iff (productBasis basis (productBasis basis basis)) _ (z,x,y)).mpr
    rintro U ⟨V,W,nv,⟨L,H,l,h,box⟩,cover⟩
    apply dnBind (data _ _ _ _ join _ _ _ nv l h)
    rintro ⟨i,j,k,seen,v,lj,hk⟩
    exact dnPure ⟨(i,j,k),seen,cover _ _ v (box _ _ lj hk)⟩

end Edition.WeakObservations

#print axioms Edition.WeakObservations.OpenBasis
#print axioms Edition.WeakObservations.orderBasis
#print axioms Edition.WeakObservations.productBasis
#print axioms Edition.WeakObservations.inducedBasis
#print axioms Edition.WeakObservations.ComplementClosure
#print axioms Edition.WeakObservations.complementClosure_iff
#print axioms Edition.WeakObservations.NegativeClosed
#print axioms Edition.WeakObservations.NegativeClosure
#print axioms Edition.WeakObservations.negativeClosure_iff
#print axioms Edition.WeakObservations.adherentOfClosedContainers
#print axioms Edition.WeakObservations.ClosureRange
#print axioms Edition.WeakObservations.weakRangeOfClosure
#print axioms Edition.WeakObservations.NestedClosure
#print axioms Edition.WeakObservations.nestedClosure_iff
#print axioms Edition.WeakObservations.LiteralClosed
#print axioms Edition.WeakObservations.LiteralClosure
#print axioms Edition.WeakObservations.DoubleNegationOpenBasis
#print axioms Edition.WeakObservations.literalClosure_to_hits
#print axioms Edition.WeakObservations.hits_to_stable_closed
