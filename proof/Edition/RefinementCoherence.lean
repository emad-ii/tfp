import Edition.WeakHistory
import Edition.StrictProduct
set_option genInjectivity false

namespace Edition.RefinementCoherence
open Probability OperationalProduct
open OperationalReadout (Events Raw)
open OperationalJoin (OrderLaws)
universe u v w

private theorem densePair {X : Type u} {Y : Type v} {N : Space X} {M : Space Y}
    {P : X → Prop} {Q : Y → Prop} (hp : Dense N P) (hq : Dense M Q) :
    Dense (product N M) (fun p => P p.1 ∧ Q p.2) := by
  rintro ⟨x,y⟩ U ⟨V,W,v,w,both⟩
  obtain ⟨a,pa,va⟩ := hp x V v
  obtain ⟨b,qb,wb⟩ := hq y W w
  exact ⟨(a,b),⟨pa,qb⟩,both a b va wb⟩

private theorem rowAssoc (a b c : Nat) : row (row a b) c = row a (row b c) := by
  apply Nat.succ.inj
  change row (row a b) c + 1 = row a (row b c) + 1
  rw [row_den (row a b) c,row_den a b,row_den a (row b c),row_den b c,Arithmetic.mul_assoc]

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {op : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join op) (P : PresentedJoin.Presentation C)
variable (F : WeakObservations.Sections C O op) (D : WeakObservations.JointReadings R (topology C O))

include C O R P F D

private theorem table : RationalProducts G op :=
  WeakObservations.table (PresentedJoin.hullOrder C P) (PresentedJoin.hullLaws C O P)
    (PresentedJoin.liftedReader C P R) (PresentedJoin.hullPartial C O P)
    (WeakObservations.hullSections C O P F) (WeakObservations.hullJoint C O P R D)

omit C O R P F D in
private theorem valid {d i e j : Nat} (hi : i ≤ d+1) (hj : j ≤ e+1) :
    i*j ≤ row d e + 1 := (row_den d e).symm ▸ Nat.mul_le_mul hi hj

/-- No associativity of the scalar operation is assumed. The two iterated
products agree on triples of original marks, then at every input. -/
theorem product_assoc (x y z : S) : op (op x y) z = op x (op y z) := by
  let N := topology C O
  let T := product N (product N N)
  have ctrl : Local (product N N) N (fun p => op p.1 p.2) :=
    ofContinuous (WeakObservations.presented_continuous C O P R F D)
  have fst : Local T N (fun p => p.1) := localFst _ _
  have snd : Local T N (fun p => p.2.1) := localComp (localSnd _ _) (localFst _ _)
  have last : Local T N (fun p => p.2.2) := localComp (localSnd _ _) (localSnd _ _)
  have left := localComp (localPair (localComp (localPair fst snd) ctrl) last) ctrl
  have right := localComp (localPair fst (localComp (localPair snd last) ctrl)) ctrl
  have allmarks := densePair (markDense C O) (densePair (markDense C O) (markDense C O))
  apply extendTight (lt := C.lt) (fun h k => C.antisymm (C.closedOrder k) (C.closedOrder h))
    (separatedRays C O) allmarks left right _ (x,y,z)
  rintro ⟨x',y',z'⟩ ⟨⟨a,i,hi,rfl⟩,⟨b,j,hj,rfl⟩,⟨c,k,hk,rfl⟩⟩
  change op (op _ _) _ = op _ (op _ _)
  have m := table C O R P F D
  rw [m a i b j hi hj,m b j c k hj hk,m _ _ c k (valid hi hj) hk,
      m a i _ _ hi (valid hj hk),rowAssoc,Arithmetic.mul_assoc]

private theorem factorStrict {x y z : S} (p : C.lt G.bottom z) (gap : C.lt x y) :
    C.lt (op z x) (op z y) :=
  (StrictProduct.strict_factors C O op (fun {_a b d _e} ad be =>
     C.trans (F.leftMono b ad) (F.rightMono d be)) (table C O R P F D) p gap).1

omit O R P F D in
private theorem notnotPositive {a : S} (h : a ≠ G.bottom) :
    ¬¬ C.lt G.bottom a :=
  fun fail => h (C.antisymm (C.closedOrder fail) (C.bottom_le a))

/-- The operational refinement requires only non-nullness. Equality after
multiplication by such a factor already determines the second reading. -/
theorem cancel_factor {a x y : S} (ha : a ≠ G.bottom) (equal : op a x = op a y) : x = y := by
  have noGap {s t : S} (eqn : op a s = op a t) : ¬ C.lt s t := by
    intro gap
    apply notnotPositive C ha
    intro pos
    exact C.incompatible (factorStrict C O R P F D pos gap) (eqn ▸ C.refl _)
  exact C.antisymm (C.closedOrder (noGap equal.symm)) (C.closedOrder (noGap equal))

theorem product_bottom (x : S) : op x G.bottom = G.bottom := by
  have m := table C O R P F D 0 1 0 0 (Nat.le_refl 1) (Nat.zero_le _)
  have edge : op G.top G.bottom = G.bottom := by
    change op (G.mark 0 (0+1)) (G.mark 0 0) = G.mark (row 0 0) 0 at m
    rw [G.last,G.first,G.first] at m
    exact m
  have bound : C.le (op x G.bottom) (op G.top G.bottom) := F.leftMono G.bottom (pointBelowTop C x)
  rw [edge] at bound
  exact C.antisymm bound (C.bottom_le _)

theorem nonnull_product {x y : S} (hx : x ≠ G.bottom) (hy : y ≠ G.bottom) :
    op x y ≠ G.bottom := by
  intro zero
  exact hy (cancel_factor C O R P F D hx (zero.trans (product_bottom C O R P F D x).symm))

theorem nonnull_meet (c : K) (a b : E) (ha : R.read c a ≠ G.bottom)
    (hb : R.read (R.after c a ha) b ≠ G.bottom) : R.read c (B.meet a b) ≠ G.bottom :=
  (R.meetRead c a b ha).symm ▸ nonnull_product C O R P F D ha hb

/-- Nested and single positive refinements agree on the reading of every
subsequent event, even when their actual context objects differ. -/
theorem sequential_refinement (meetAssoc : ∀ a b e, B.meet (B.meet a b) e = B.meet a (B.meet b e))
    (c : K) (a b : E) (ha : R.read c a ≠ G.bottom)
    (hb : R.read (R.after c a ha) b ≠ G.bottom) (e : E) :
    R.read (R.after (R.after c a ha) b hb) e =
      R.read (R.after c (B.meet a b) (nonnull_meet C O R P F D c a b ha hb)) e := by
  let hab := nonnull_meet C O R P F D c a b ha hb
  apply cancel_factor C O R P F D hab
  calc
    _ = op (op (R.read c a) (R.read (R.after c a ha) b))
           (R.read (R.after (R.after c a ha) b hb) e) := by rw [R.meetRead c a b ha]
    _ = op (R.read c a) (op (R.read (R.after c a ha) b)
           (R.read (R.after (R.after c a ha) b hb) e)) := product_assoc C O R P F D _ _ _
    _ = R.read c (B.meet a (B.meet b e)) := by rw [R.meetRead c a _ ha, R.meetRead _ b e hb]
    _ = R.read c (B.meet (B.meet a b) e) := congrArg (R.read c) (meetAssoc a b e).symm
    _ = _ := R.meetRead c (B.meet a b) e hab

/-- A route records its actual contexts. Its event is the left-associated
Boolean intersection of the tests that were used. -/
inductive Route (R : Raw (K := K) B G.bottom G.top G.join op) : K → K → E → Type (max v w) where
  | first (c : K) (a : E) (h : R.read c a ≠ G.bottom) : Route R c (R.after c a h) a
  | step {c k a} (past : Route R c k a) (b : E) (h : R.read k b ≠ G.bottom) :
      Route R c (R.after k b h) (B.meet a b)

/-- Every reached reading after a finite nonempty route is determined by
the single joint reading with the route event, at the initial context. -/
theorem route_joint (assoc : ∀ a b e, B.meet (B.meet a b) e = B.meet a (B.meet b e))
    {c k a} (route : Route R c k a) :
    R.read c a ≠ G.bottom ∧ ∀ e, R.read c (B.meet a e) = op (R.read c a) (R.read k e) := by
  induction route with
  | first a h => exact ⟨h,fun e => R.meetRead c a e h⟩
  | @step k a route b h ih =>
    have joint := ih.2 b
    refine ⟨joint.symm ▸ nonnull_product C O R P F D ih.1 h,?_⟩
    intro e
    rw [assoc,ih.2 (B.meet b e),R.meetRead k b e h,joint,product_assoc C O R P F D]

theorem route_collapse (assoc : ∀ a b e, B.meet (B.meet a b) e = B.meet a (B.meet b e))
    {c k a} (route : Route R c k a) (e : E) :
    R.read k e = R.read (R.after c a (route_joint C O R P F D assoc route).1) e := by
  obtain ⟨h,all⟩ := route_joint C O R P F D assoc route
  exact cancel_factor C O R P F D h ((all e).symm.trans (R.meetRead c a e h))

/-- Two different compatible realizations of the scalar operator on the
same grid yield pointwise equal operations. Their context labels need not agree. -/
theorem compatible_products {K' : Type w} {E' : Type v} {B' : Events E'} {g : S → S → S}
    (R' : Raw (K := K') B' G.bottom G.top G.join g)
    (F' : WeakObservations.Sections C O g) (D' : WeakObservations.JointReadings R' (topology C O))
    (a b : S) : op a b = g a b :=
  (WeakObservations.presented_product_iff C O P R' F' D' a b _).mp
    ((WeakObservations.presented_product_iff C O P R F D a b _).mpr rfl)

private theorem commutes (x y : S) : op x y = op y x :=
  WeakObservations.commutes (PresentedJoin.hullOrder C P) (PresentedJoin.hullLaws C O P)
    (PresentedJoin.hullPartial C O P) (PresentedJoin.liftedReader C P R)
    (WeakObservations.hullSections C O P F) (WeakObservations.hullJoint C O P R D) x y

/-- Equality of the reached readings is both necessary and sufficient for
the equality of the two cross-weighted joint observations at the start.
The conditioning events and their initial weights may differ. -/
theorem route_observable_iff (assoc : ∀ a b e, B.meet (B.meet a b) e = B.meet a (B.meet b e))
    {c k l a b} (first : Route R c k a) (second : Route R c l b) (e : E) :
    R.read k e = R.read l e ↔
      op (R.read c b) (R.read c (B.meet a e)) = op (R.read c a) (R.read c (B.meet b e)) := by
  obtain ⟨ha,x⟩ := route_joint C O R P F D assoc first
  obtain ⟨hb,y⟩ := route_joint C O R P F D assoc second
  rw [x e,y e,← product_assoc C O R P F D,← product_assoc C O R P F D,
      commutes C O R P F D (R.read c b) (R.read c a)]
  exact ⟨congrArg _,cancel_factor C O R P F D (nonnull_product C O R P F D ha hb)⟩

#print axioms densePair
#print axioms rowAssoc
#print axioms table
#print axioms valid
end Edition.RefinementCoherence
#print axioms Edition.RefinementCoherence.product_assoc
#print axioms Edition.RefinementCoherence.cancel_factor
#print axioms Edition.RefinementCoherence.product_bottom
#print axioms Edition.RefinementCoherence.nonnull_product
#print axioms Edition.RefinementCoherence.nonnull_meet
#print axioms Edition.RefinementCoherence.sequential_refinement
#print axioms Edition.RefinementCoherence.route_joint
#print axioms Edition.RefinementCoherence.route_collapse
#print axioms Edition.RefinementCoherence.compatible_products
#print axioms Edition.RefinementCoherence.route_observable_iff
