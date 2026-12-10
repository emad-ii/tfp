import Edition.OperationalReadout
import Edition.OrderBasis
import Edition.JoinDensity
set_option genInjectivity false

namespace Edition.OperationalProduct
open Edition.Probability
open Edition.OperationalContinuity (DN dnBind dnPure)
open Edition.OperationalReadout (Events Raw)
universe u v w t

/-- Neighborhood operations on an ordinary topological carrier. -/
structure Space (X : Type u) extends Neighborhoods X where
  whole : ∀ x, near x (fun _ => True)
  weaken : ∀ {x U V}, near x U → (∀ p, U p → V p) → near x V
  center : ∀ {x U}, near x U → U x

variable {X : Type u} {Y : Type v} {Z : Type w}
def product (N : Space X) (M : Space Y) : Space (X × Y) where
  near p U := ∃ V W, N.near p.1 V ∧ M.near p.2 W ∧ ∀ x y, V x → W y → U (x,y)
  inter := by
    rintro p U U' ⟨V,W,v,w,h⟩ ⟨V',W',v',w',h'⟩
    exact ⟨_,_,N.inter v v',M.inter w w',fun a b va wb =>
      ⟨h a b va.1 wb.1,h' a b va.2 wb.2⟩⟩
  whole p := ⟨_,_,N.whole p.1,M.whole p.2,fun _ _ _ _ => True.intro⟩
  weaken := by
    rintro p U U' ⟨V,W,v,w,h⟩ sub
    exact ⟨V,W,v,w,fun a b va wb => sub _ (h a b va wb)⟩
  center := by
    rintro ⟨x,y⟩ U ⟨V,W,v,w,h⟩
    exact h x y (N.center v) (M.center w)

def induced (f : X → Y) (M : Space Y) : Space X where
  near x U := ∃ V, M.near (f x) V ∧ ∀ a, V (f a) → U a
  inter := by
    rintro x U U' ⟨V,v,h⟩ ⟨W,w,k⟩
    exact ⟨_,M.inter v w,fun a ha => ⟨h a ha.1,k a ha.2⟩⟩
  whole x := ⟨_,M.whole (f x),fun _ _ => True.intro⟩
  weaken := by
    rintro x U U' ⟨V,v,h⟩ k
    exact ⟨V,v,fun a ha => k a (h a ha)⟩
  center := by rintro x U ⟨V,v,h⟩; exact h x (M.center v)

def Local (N : Space X) (M : Space Y) (f : X → Y) : Prop :=
  ∀ x U, M.near (f x) U → DN (N.near x (fun a => U (f a)))

theorem ofContinuous {N : Space X} {M : Space Y} {f : X → Y}
    (h : Continuous N.toNeighborhoods M.toNeighborhoods f) : Local N M f :=
  fun x U n => dnPure (h x U n)

theorem localPair {N : Space X} {M : Space Y} {K : Space Z}
    {f : X → Y} {g : X → Z} (hf : Local N M f) (hg : Local N K g) :
    Local N (product M K) (fun x => (f x,g x)) := by
  rintro x U ⟨V,W,v,w,h⟩
  apply dnBind (hf x V v)
  intro vn
  apply dnBind (hg x W w)
  intro wn
  exact dnPure (N.weaken (N.inter vn wn) (fun a ha => h _ _ ha.1 ha.2))

theorem localComp {N : Space X} {M : Space Y} {K : Space Z}
    {f : X → Y} {g : Y → Z} (hf : Local N M f) (hg : Local M K g) :
    Local N K (fun x => g (f x)) :=
  fun x U n => dnBind (hg (f x) U n) (fun h => hf x _ h)

theorem localFst (N : Space X) (M : Space Y) : Local (product N M) N Prod.fst :=
  fun p U h => dnPure ⟨U,_,h,M.whole p.2,fun _ _ u _ => u⟩

theorem localSnd (N : Space X) (M : Space Y) : Local (product N M) M Prod.snd :=
  fun p U h => dnPure ⟨_,U,N.whole p.1,h,fun _ _ _ v => v⟩

theorem localInduced (f : X → Y) (M : Space Y) : Local (induced f M) M f :=
  fun _ U h => dnPure ⟨U,h,fun _ w => w⟩

theorem localConst (N : Space X) (M : Space Y) (y : Y) : Local N M (fun _ => y) :=
  fun x _ h => dnPure (N.weaken (N.whole x) (fun _ _ => M.center h))

/-- Constructive Hausdorff separation only for a positive *strict comparison*.
A mere negation of equality never serves as an apartness witness. -/
def StrictSeparation (M : Space Y) (A : OrderedAddition Y) : Prop :=
  ∀ {a b}, A.lt a b → ∃ U V, M.near a U ∧ M.near b V ∧ ∀ y, U y → V y → False

def Dense (N : Space X) (D : X → Prop) : Prop :=
  ∀ x U, N.near x U → ∃ p, D p ∧ U p

theorem extendTight {N : Space X} {M : Space Y} {lt : Y → Y → Prop}
    (tight : ∀ {a b}, (¬ lt a b) → (¬ lt b a) → a = b)
    (sep : ∀ {a b}, lt a b → ∃ U V, M.near a U ∧ M.near b V ∧ ∀ y, U y → V y → False) {D : X → Prop} (dense : Dense N D)
    {f g : X → Y} (hf : Local N M f) (hg : Local N M g)
    (agree : ∀ x, D x → f x = g x) (x : X) : f x = g x := by
  have excludes (s t : X → Y) (hs : Local N M s) (ht : Local N M t)
      (eqn : ∀ p, D p → s p = t p) : ¬ lt (s x) (t x) := by
    intro apart
    obtain ⟨U,V,nu,nv,dis⟩ := sep apart
    apply hs x U nu
    intro hu
    apply ht x V nv
    intro hv
    obtain ⟨p,dp,sp,tp⟩ := dense _ _ (N.inter hu hv)
    exact dis _ (eqn p dp ▸ sp) tp
  exact tight (excludes f g hf hg agree) (excludes g f hg hf (fun p h => (agree p h).symm))

/-- The topology of the admissible graph uses the actual two input coordinates.
Continuity of its output below is exactly continuity of D3's partial join. -/
def joinSpace {S : Type u} (G : Grid S) (N : Space S) : Space (JoinPoint G) :=
  induced (fun t => (t.left,t.right)) (product N N)

variable {S : Type u} {G : Grid S} {E : Type v} {K : Type w} {B : Events E}
variable {op : S → S → S}

def measured (R : Raw (K := K) B G.bottom G.top G.join op)
    (z x y : S) : Prop :=
  ∃ (c : K) (a b d : E) (h : R.read c a ≠ G.bottom),
    B.disjoint b d ∧ z = R.read c a ∧ x = R.read (R.after c a h) b ∧ y = R.read (R.after c a h) d

/-- D3 as actual input observations, without a continuity claim for their outputs. -/
def JointReadings (R : Raw (K := K) B G.bottom G.top G.join op) (N : Space S) : Prop :=
  ∀ z x y r, G.join x y r → ∀ U V W, N.near z U → N.near x V → N.near y W →
    ∃ z' x' y', measured R z' x' y' ∧ U z' ∧ V x' ∧ W y'

theorem jointDense (R : Raw (K := K) B G.bottom G.top G.join op) (N : Space S)
    (actual : JointReadings R N) :
    Dense (product N (joinSpace G N)) (OperationalReadout.observed R) := by
  rintro ⟨z,t⟩ U ⟨V,W,v,w,contains⟩
  obtain ⟨A,⟨L,H,l,h,rect⟩,lift⟩ := w
  obtain ⟨_,_,_,⟨c,a,b,d,ha,dis,rfl,rfl,rfl⟩,cv,cl,ch⟩ :=
    actual z t.left t.right t.result t.valid V L H v l h
  let k := R.after c a ha
  let j : JoinPoint G := ⟨R.read k b,R.read k d,R.read k (B.union b d),R.disjointRead k b d dis⟩
  exact ⟨(R.read c a,j),⟨c,a,b,d,ha,dis,rfl,rfl,rfl,rfl⟩,
    contains _ _ cv (lift j (rect _ _ cl ch))⟩

theorem positiveDense (R : Raw (K := K) B G.bottom G.top G.join op) (N : Space S)
    (actual : JointReadings R N) :
    Dense N (fun z => ∃ c a, R.read c a ≠ G.bottom ∧ z = R.read c a) := by
  intro z U near
  obtain ⟨i,x,y,⟨c,a,b,d,ha,_,eq,_,_⟩,iz,_,_⟩ :=
    actual z _ _ _ (G.step 0 0 (Nat.zero_lt_succ 0)) U _ _ near (N.whole _) (N.whole _)
  exact ⟨i,⟨c,a,ha,eq⟩,iz⟩
end Edition.OperationalProduct
