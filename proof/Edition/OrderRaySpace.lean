import Edition.OperationalProduct
set_option genInjectivity false

namespace Edition.OperationalProduct
open Edition.OperationalContinuity
universe u v
variable {X : Type u} {Y : Type v}

/-- Relative order topology, including neighborhoods at a closed endpoint.
No fictitious output strictly below bottom or above top is required. -/
inductive Ray (X : Type u) where
  | above (a : X)
  | below (b : X)

def holds (C : OrderCore X) : Ray X → X → Prop
  | .above a, x => C.lt a x
  | .below b, x => C.lt x b

def window (C : OrderCore X) : List (Ray X) → X → Prop
  | [], _ => True
  | a::tail, x => holds C a x ∧ window C tail x

theorem windowAppend (C : OrderCore X) (V W : List (Ray X)) (x : X) :
    window C (V ++ W) x ↔ window C V x ∧ window C W x := by
  induction V with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  | cons a tail ih =>
    exact ⟨fun h => ⟨⟨h.1,(ih.mp h.2).1⟩,(ih.mp h.2).2⟩,
      fun h => ⟨h.1.1,ih.mpr ⟨h.1.2,h.2⟩⟩⟩

def orderSpace (C : OrderCore X) : Space X where
  near x U := ∃ L : List (Ray X), window C L x ∧ ∀ t, window C L t → U t
  inter := by
    rintro x U V ⟨L,l,us⟩ ⟨M,m,vs⟩
    exact ⟨L++M,(windowAppend _ _ _ _).mpr ⟨l,m⟩,fun y w =>
      ⟨us y ((windowAppend _ _ _ _).mp w).1,vs y ((windowAppend _ _ _ _).mp w).2⟩⟩
  whole x := ⟨[],True.intro,fun _ _ => True.intro⟩
  weaken := by rintro x U V ⟨L,l,h⟩ k; exact ⟨L,l,fun y w => k _ (h y w)⟩
  center := by rintro x U ⟨_,hx,h⟩; exact h _ hx

theorem rayNear (C : OrderCore X) (r : Ray X) (x : X) (h : holds C r x) :
    (orderSpace C).near x (holds C r) := ⟨[r],⟨h,True.intro⟩,fun _ hy => hy.1⟩

theorem raysGiveLocal {T : Space X} (C : OrderCore Y) (f : X → Y)
    (ray : ∀ x r, holds C r (f x) → DN (T.near x (fun t => holds C r (f t)))) :
    Local T (orderSpace C) f := by
  rintro x U ⟨L,hx,cover⟩
  have win (L : List (Ray Y)) : window C L (f x) →
      DN (T.near x (fun t => window C L (f t))) := by
    induction L with
    | nil => exact fun _ => dnPure (T.whole x)
    | cons r tail ih =>
      intro h
      exact dnBind (ray x r h.1) (fun a =>
        dnBind (ih h.2) (fun b => dnPure (T.inter a b)))
  exact dnBind (win L hx) (fun v => dnPure (T.weaken v (fun t h => cover _ h)))

theorem closedAboveNear (D : Scale X) {x a : X} (h : BelowAt D x a) :
    (orderSpace D.toOrderCore).near x (D.le a) := by
  rcases h with rfl | h
  · exact (orderSpace _).weaken ((orderSpace _).whole x) (fun p _ => D.least p)
  · exact (orderSpace _).weaken (rayNear D.toOrderCore (.above a) x h) (fun _ v => D.weak v)

theorem closedBelowNear (D : Scale X) {x a : X} (h : AboveAt D x a) :
    (orderSpace D.toOrderCore).near x (fun p => D.le p a) := by
  rcases h with rfl | h
  · exact (orderSpace _).weaken ((orderSpace _).whole x) (fun p _ => D.greatest p)
  · exact (orderSpace _).weaken (rayNear D.toOrderCore (.below a) x h) (fun _ v => D.weak v)

/-- D2 alone gives local control under pointwise double negation in the actual
relative order topologies, at interior and endpoint outputs alike. -/
theorem operationLocal (D : Scale X) (C : DenseScale Y) (f : X → X → Y)
    (ml : ∀ y, Monotone D C (fun x => f x y)) (mr : ∀ x, Monotone D C (f x))
    (dl : ∀ y, DenseRangeBetween D C (fun x => f x y))
    (dr : ∀ x, DenseRangeBetween D C (f x)) :
    Local (product (orderSpace D.toOrderCore) (orderSpace D.toOrderCore))
      (orderSpace C.toOrderCore) (fun p => f p.1 p.2) := by
  apply raysGiveLocal
  rintro ⟨x,y⟩ r h
  cases r with
  | above l =>
    apply dnBind (dnLowerProbe D C _ (ml y) (dl y) x l h)
    rintro ⟨a,ax,la⟩
    apply dnBind (dnLowerProbe D C _ (mr a) (dr a) y l la)
    rintro ⟨b,by',lb⟩
    exact dnPure ⟨_,_,closedAboveNear D ax,closedAboveNear D by',fun s t as' bt =>
      C.ltLe (C.ltLe lb (mr a bt)) (ml t as')⟩
  | below r =>
    apply dnBind (dnUpperProbe D C _ (ml y) (dl y) x r h)
    rintro ⟨a,xa,ar⟩
    apply dnBind (dnUpperProbe D C _ (mr a) (dr a) y r ar)
    rintro ⟨b,yb,br⟩
    exact dnPure ⟨_,_,closedBelowNear D xa,closedBelowNear D yb,fun s t sa tb =>
      C.leLt (ml t sa) (C.leLt (mr a tb) br)⟩

theorem strictOrderSeparation (C : DenseScale Y) (A : Edition.Probability.OrderedAddition Y)
    (strict : ∀ a b, A.lt a b ↔ C.lt a b) :
    StrictSeparation (orderSpace C.toOrderCore) A := by
  intro a b ab
  obtain ⟨m,am,mb⟩ := C.between ((strict _ _).mp ab)
  exact ⟨_,_,rayNear C.toOrderCore (.below m) a am,rayNear C.toOrderCore (.above m) b mb,
    fun _ u v => C.incompatible u (C.weak v)⟩

end Edition.OperationalProduct
