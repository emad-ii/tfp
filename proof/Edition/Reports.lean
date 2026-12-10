import Edition.RelationalMethod

set_option genInjectivity false

namespace Edition.Reports

universe u v w z

/-- Pointwise action laws supplied by any functor from a groupoid to types. -/
structure Action (C : Type u) (F : C → Type v) where
  Hom : C → C → Type w
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  act : ∀ {x y}, Hom x y → F x → F y
  actComp : ∀ {x y z} (f : Hom x y) (g : Hom y z) (a : F x),
    act (comp f g) a = act g (act f a)
  actInvLeft : ∀ {x y} (f : Hom x y) (a : F x), act (inv f) (act f a) = a
  actInv : ∀ {x y} (f : Hom x y) (a : F y), act f (act (inv f) a) = a

namespace Action

variable {C : Type u} {F : C → Type v} (A : Action.{u,v,w} C F) {b : C}

def Fixed (a : F b) : Prop := ∀ f : A.Hom b b, A.act f a = a

def Natural (s : ∀ x, F x) : Prop :=
  ∀ {x y} (f : A.Hom x y), A.act f (s x) = s y

theorem independent {a : F b} (fixed : A.Fixed a) {x} (p q : A.Hom b x) :
    A.act p a = A.act q a := calc
  A.act p a = A.act q (A.act (A.inv q) (A.act p a)) := (A.actInv q _).symm
  _ = A.act q (A.act (A.comp p (A.inv q)) a) := congrArg (A.act q) (A.actComp p (A.inv q) a).symm
  _ = A.act q a := congrArg (A.act q) (fixed _)

def orbit (a : F b) (x : C) (v : F x) : Prop :=
  ∃ f : A.Hom b x, A.act f a = v

/-- The orbit is uniquely inhabited in Prop at every object with the original
mere connectedness. No global representative of a path is selected. -/
theorem orbit_unique (connected : ∀ x, Nonempty (A.Hom b x))
    {a : F b} (fixed : A.Fixed a) (x : C) :
    ∃ v, A.orbit a x v ∧ ∀ t, A.orbit a x t → t = v := by
  obtain ⟨p⟩ := connected x
  exact ⟨A.act p a, ⟨p, rfl⟩, fun _ ⟨q,h⟩ => h.symm.trans (A.independent fixed q p)⟩

theorem orbit_natural {a : F b} (fixed : A.Fixed a) {x y} (f : A.Hom x y) (v : F x) :
    A.orbit a x v ↔ A.orbit a y (A.act f v) := by
  constructor
  · intro ⟨p,h⟩
    exact ⟨A.comp p f, (A.actComp p f a).trans (congrArg (A.act f) h)⟩
  · intro ⟨q,h⟩
    let p := A.comp q (A.inv f)
    have k : A.act f (A.act p a) = A.act f v :=
      (A.actComp p f a).symm.trans ((A.independent fixed _ q).trans h)
    exact ⟨p, (A.actInvLeft f _).symm.trans ((congrArg (A.act (A.inv f)) k).trans (A.actInvLeft f v))⟩

/-- With explicit paths, evaluation and transport also give actual maps of
point data. The inverse equations are pointwise on sections. -/
theorem evaluation_transport (path : ∀ x, A.Hom b x) :
    (∀ (a : F b), A.Fixed a →
      A.Natural (fun x => A.act (path x) a) ∧ A.act (path b) a = a) ∧
    (∀ (s : ∀ x, F x), A.Natural s →
      A.Fixed (s b) ∧ ∀ x, A.act (path x) (s b) = s x) := by
  constructor
  · intro a fixed
    exact ⟨fun {x y} h => (A.actComp _ h a).symm.trans (A.independent fixed _ (path y)), fixed _⟩
  · intro s natural
    exact ⟨fun h => natural h, fun x => natural (path x)⟩

theorem natural_graph (connected : ∀ x, Nonempty (A.Hom b x))
    (s : ∀ x, F x) (natural : A.Natural s) (x : C) (v : F x) :
    A.orbit (s b) x v ↔ s x = v := by
  constructor
  · intro ⟨p,h⟩
    exact (natural p).symm.trans h
  · intro e
    obtain ⟨p⟩ := connected x
    exact ⟨p,(natural p).trans e⟩

/-- Conversely any total, single-valued family transported by the action
is exactly the orbit of its value at the base. Mere connectedness is sufficient. -/
theorem graph_fixed_iff (connected : ∀ x, Nonempty (A.Hom b x))
    (R : (x : C) → F x → Prop) :
    ((∀ x, ∃ v, R x v ∧ ∀ t, R x t → t = v) ∧
      ∀ {x y} (f : A.Hom x y) (v : F x), R x v → R y (A.act f v)) ↔
    ∃ a : F b, A.Fixed a ∧ ∀ x v, R x v ↔ A.orbit a x v := by
  constructor
  · intro ⟨total,forward⟩
    obtain ⟨a,ha,only⟩ := total b
    refine ⟨a,fun f => only _ (forward f a ha),?_⟩
    intro x v
    constructor
    · intro hv
      obtain ⟨p⟩ := connected x
      obtain ⟨_,_,uniq⟩ := total x
      exact ⟨p,(uniq _ (forward p a ha)).trans (uniq v hv).symm⟩
    · intro ⟨p,hp⟩
      exact hp ▸ forward p a ha
  · intro ⟨a,fixed,rep⟩
    constructor
    · intro x
      obtain ⟨v,hv,only⟩ := A.orbit_unique connected fixed x
      exact ⟨v,(rep x v).mpr hv,fun t ht => only t ((rep x t).mp ht)⟩
    · intro x y f v hv
      exact (rep y _).mpr ((A.orbit_natural fixed f v).mp ((rep x v).mp hv))

end Action

open Foundation.RelationalMethod (answer)

/-- The forward and reverse candidates are the two directions of the released
candidate equivalence. Surjectivity alone suffices here. Outputs are compared
in the given setoids, including the comparison between the two report maps. -/
theorem complete_transport {H : Type u} {K : Type v} {O : Type w} {P : Type z}
    (ok : H → Prop) (out : H → O) (s : Setoid O)
    (ok' : K → Prop) (out' : K → P) (t : Setoid P)
    (c : H → K) (v : O → P) (cover : ∀ k, ∃ h, c h = k)
    (feas : ∀ h, ok h ↔ ok' (c h)) (equiv : ∀ a b, s.r a b ↔ t.r (v a) (v b))
    (read : ∀ h, t.r (v (out h)) (out' (c h)))
    (R : O → Prop) (S : P → Prop)
    (sound : ∀ a, R a → answer ok out s a) (exhaustive : ∀ a, answer ok out s a → R a)
    (sound' : ∀ a, S a → answer ok' out' t a) (exhaustive' : ∀ a, answer ok' out' t a → S a) :
    (∀ a, R a ↔ answer ok out s a) ∧ (∀ a, S a ↔ answer ok' out' t a) ∧
      ∀ p, (∃ a, R a ∧ t.r (v a) p) ↔ S p := by
  refine ⟨fun a => ⟨sound a,exhaustive a⟩, fun p => ⟨sound' p,exhaustive' p⟩, ?_⟩
  intro p
  constructor
  · intro ⟨a,hR,hit⟩
    obtain ⟨h,hh,ha⟩ := sound a hR
    exact exhaustive' p ⟨c h,(feas h).mp hh,
      t.trans (t.symm (read h)) (t.trans ((equiv _ _).mp ha) hit)⟩
  · intro hp
    obtain ⟨k,hk,hit⟩ := sound' p hp
    obtain ⟨h,rfl⟩ := cover k
    exact ⟨out h,exhaustive _ ⟨h,(feas h).mpr hk,s.refl _⟩,t.trans (read h) hit⟩

/-- The empty report is sound and exhaustive exactly on an impossible problem. -/
theorem empty_complete {H : Type u} {O : Type v} (ok : H → Prop) (out : H → O)
    (s : Setoid O) :
    (∀ h, ¬ ok h) ↔
    (∀ o, False → answer ok out s o) ∧ (∀ o, answer ok out s o → False) :=
  ⟨fun denied => ⟨fun _ h => h.elim, fun _ ⟨h,hh,_⟩ => denied h hh⟩,
   fun h x hx => h.2 (out x) ⟨x,hx,s.refl _⟩⟩

/-- A report of a triple tests all elements and arguments, including none as
a possible selector reading. It does not identify predicate/function codes. -/
structure Reading (C : Type u) (V : Type v) (I : Type w) (O : Type z) where
  support : C → Prop
  choose : Option V
  operation : I → O

namespace Reading
variable {C : Type u} {V : Type v} {I : Type w} {O : Type z}
abbrev Agrees (a b : Reading C V I O) : Prop :=
  (∀ c, a.support c ↔ b.support c) ∧ a.choose = b.choose ∧ ∀ i, a.operation i = b.operation i
theorem agrees_refl (a : Reading C V I O) : a.Agrees a := ⟨fun _ => Iff.rfl,rfl,fun _ => rfl⟩
theorem agrees_symm {a b : Reading C V I O} (h : a.Agrees b) : b.Agrees a :=
  ⟨fun c => (h.1 c).symm,h.2.1.symm,fun i => (h.2.2 i).symm⟩
theorem agrees_trans {a b d : Reading C V I O} (h : a.Agrees b) (k : b.Agrees d) : a.Agrees d :=
  ⟨fun c => (h.1 c).trans (k.1 c),h.2.1.trans k.2.1,fun i => (h.2.2 i).trans (k.2.2 i)⟩

def atGround {X G : Type _} (q : X → G) (f : X → Reading C V I O) (g : G) (r : Reading C V I O) : Prop :=
  ∃ x, q x = g ∧ (f x).Agrees r

theorem three_readings_descend {X G : Type _} (q : X → G) (onto : ∀ g, ∃ x, q x = g)
    (f : X → Reading C V I O) :
    (∀ x y, q x = q y → (f x).Agrees (f y)) ↔
      ∀ g, ∃ r, atGround q f g r ∧ ∀ t, atGround q f g t → r.Agrees t := by
  constructor
  · intro inv g
    obtain ⟨x,hx⟩ := onto g
    exact ⟨f x,⟨x,hx,agrees_refl _⟩,fun _ ⟨y,hy,h⟩ => agrees_trans (inv _ _ (hx.trans hy.symm)) h⟩
  · intro all x y he
    obtain ⟨_,_,hu⟩ := all (q y)
    exact agrees_trans (agrees_symm (hu _ ⟨x,he,agrees_refl _⟩)) (hu _ ⟨y,rfl,agrees_refl _⟩)
end Reading

structure Episode (G : Type u) (L : Type v) (O : Type w) where
  grounds : Option G
  conclusion : Option L
  licenses : G → L → Prop
  performs : O → G → L → Prop

theorem episode_iff {G : Type u} {L : Type v} {O : Type w} (E : Episode G L O) :
    (∃ g l o, E.grounds = some g ∧ E.conclusion = some l ∧ E.licenses g l ∧ E.performs o g l) ↔
    ((∃ g l, E.grounds = some g ∧ E.conclusion = some l ∧ E.licenses g l) ∧
      (E.grounds.isSome ∧ E.conclusion.isSome) ∧
      ∃ g l o, E.grounds = some g ∧ E.conclusion = some l ∧ E.performs o g l) := by
  constructor
  · intro ⟨g,l,o,hg,hl,ok,run⟩
    have gs : E.grounds.isSome := hg ▸ (show (some g).isSome = true from rfl)
    have ls : E.conclusion.isSome := hl ▸ (show (some l).isSome = true from rfl)
    exact ⟨⟨g,l,hg,hl,ok⟩,⟨gs,ls⟩,⟨g,l,o,hg,hl,run⟩⟩
  · intro ⟨⟨g,l,hg,hl,ok⟩,_,⟨g',l',o,hg',hl',run⟩⟩
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    exact ⟨g,l,o,hg,hl,ok,run⟩

def image {X : Type u} {A : Type v} (C : X → Prop) (f : X → A) (a : A) : Prop :=
  ∃ x, C x ∧ f x = a

theorem plural_report {X : Type u} (K R : X → Prop) (hs : ∀ x, R x → K x)
    (hc : ∀ x, K x → R x) {x y : X} (hx : K x) (hy : K y) (ne : x ≠ y) :
    (∀ z, R z ↔ K z) ∧ ∀ a, ¬ ∀ z, R z ↔ z = a :=
  ⟨fun z => ⟨hs z, hc z⟩, fun _ h => ne (((h x).mp (hc x hx)).trans ((h y).mp (hc y hy)).symm)⟩

theorem report_ext {X Y A : Type _} (C : X → Prop) (D : Y → Prop) (f : X → A) (g : Y → A)
    (forward : ∀ x, C x → ∃ y, D y ∧ f x = g y)
    (backward : ∀ y, D y → ∃ x, C x ∧ g y = f x) :
    ∀ a, image C f a ↔ image D g a := by
  intro a
  constructor
  · intro ⟨x,hx,e⟩
    obtain ⟨y,hy,h⟩ := forward x hx
    exact ⟨y,hy,h.symm.trans e⟩
  · intro ⟨y,hy,e⟩
    obtain ⟨x,hx,h⟩ := backward y hy
    exact ⟨x,hx,h.symm.trans e⟩

theorem inference_norms {X G A : Type _} (grounds : X → G) (value : X → A) (g : G) (claim : A) :
    ((∃ x, grounds x = g) ∧ ∀ x, grounds x = g → value x = claim) ↔
      ∀ a, image (fun x => grounds x = g) value a ↔ a = claim := by
  constructor
  · intro ⟨⟨w,hw⟩,h⟩ a
    exact ⟨fun ⟨x,hx,e⟩ => e.symm.trans (h x hx), fun ha => ⟨w,hw,(h w hw).trans ha.symm⟩⟩
  · intro h
    obtain ⟨w,hw,_⟩ := (h claim).mpr rfl
    exact ⟨⟨w,hw⟩,fun x hx => (h (value x)).mp ⟨x,hx,rfl⟩⟩

/-- Construct the precise fibre relation for any setoid-valued observation. -/
def fibre {M G V : Type _} (s : Setoid G) (obs : M → G) (value : M → V) (g : G) (v : V) : Prop :=
  ∃ m, s.r (obs m) g ∧ value m = v

theorem factor_on_image {M G V : Type _} (s : Setoid G) (obs : M → G) (value : M → V) :
    (∀ m n, s.r (obs m) (obs n) → value m = value n) ↔
    ∀ g, (∃ m, s.r (obs m) g) → ∃ v, fibre s obs value g v ∧ ∀ w, fibre s obs value g w → w = v := by
  constructor
  · intro h g ⟨m,hm⟩
    exact ⟨value m,⟨m,hm,rfl⟩,fun _ ⟨n,hn,he⟩ => he.symm.trans (h n m (s.trans hn (s.symm hm)))⟩
  · intro h m n same
    obtain ⟨_,_,hu⟩ := h (obs n) ⟨n,s.refl _⟩
    exact (hu _ ⟨m,same,rfl⟩).trans (hu _ ⟨n,s.refl _,rfl⟩).symm

/-- Calibration at an attained signal, for arbitrary accuracy carrier V. -/
theorem calibration_factors {H O V : Type _} (signal : H → O) (accuracy : H → V) :
    (∀ x y, signal x = signal y → accuracy x = accuracy y) ↔
    ∀ obs, (∃ x, signal x = obs) → ∃ v, (∃ x, signal x = obs ∧ accuracy x = v) ∧
      ∀ w, (∃ x, signal x = obs ∧ accuracy x = w) → w = v :=
  factor_on_image ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩ signal accuracy

/-- Every policy enters the profile relation, with no restriction on its cardinality. -/
def profileSetoid (A L : Type _) : Setoid (A → L) where
  r p q := ∀ a, p a = q a
  iseqv := ⟨fun _ _ => rfl,fun h a => (h a).symm,fun h k a => (h a).trans (k a)⟩

theorem empirical_descent {M A L V : Type _} (law : M → A → L) (value : M → V) :
    (∀ m n, (∀ a, law m a = law n a) → value m = value n) ↔
    ∀ p : A → L, (∃ m, ∀ a, law m a = p a) →
      ∃ v, (∃ m, (∀ a, law m a = p a) ∧ value m = v) ∧
        ∀ w, (∃ m, (∀ a, law m a = p a) ∧ value m = w) → w = v :=
  factor_on_image (profileSetoid A L) law value

/-- A nested report is the saturated union of all inner reports. The outer
setoid must respect each inner setoid, as is automatic for a relation on
the sigma of actual inner quotients. -/
theorem higher_answer {D : Type u} {H : D → Type v} {O : D → Type w}
    (ok : ∀ d, H d → Prop) (out : ∀ d, H d → O d) (s : ∀ d, Setoid (O d))
    (e : Setoid (Sigma O)) (respects : ∀ d a b, (s d).r a b → e.r ⟨d,a⟩ ⟨d,b⟩)
    (z : Sigma O) :
    answer (fun p : Sigma H => ok p.1 p.2) (fun p => ⟨p.1,out p.1 p.2⟩) e z ↔
      ∃ d a, answer (ok d) (out d) (s d) a ∧ e.r ⟨d,a⟩ z := by
  constructor
  · intro ⟨⟨d,h⟩,hh,he⟩
    exact ⟨d,out d h,⟨h,hh,(s d).refl _⟩,he⟩
  · intro ⟨d,a,⟨h,hh,hit⟩,he⟩
    exact ⟨⟨d,h⟩,hh,e.trans (respects _ _ _ hit) he⟩

theorem reference_class_family {I : Type u} {A : Type v} (value : I → A) (R : A → Prop) :
    ((∀ i, R (value i)) ∧ (∀ a, R a → ∃ i, value i = a)) ↔
      ∀ a, R a ↔ ∃ i, value i = a := by
  constructor
  · intro ⟨exhaustive,sound⟩ a
    exact ⟨sound a,fun ⟨i,h⟩ => h ▸ exhaustive i⟩
  · intro h
    exact ⟨fun i => (h _).mpr ⟨i,rfl⟩,fun a => (h a).mp⟩

/-- Exact unrestricted principle in §16.7 with set membership expanded. -/
def RouteRule : Prop :=
  ∀ (W : Type) (P Q accept old new : W → Prop), (∀ w, P w → Q w) →
    (∀ w, old w → accept w → P w) →
    (∀ w, old w → accept w → Q w) ∧
      ((∀ w, old w ∨ new w → accept w → Q w) ↔
        ∀ w, new w ∧ ¬ old w → accept w → Q w)

/-- Only the newly presented worlds require a decision of previous membership. -/
theorem route_domain_change {W : Type u} (P Q accept old new : W → Prop)
    (entails : ∀ w, P w → Q w) (sound : ∀ w, old w → accept w → P w)
    (decideOld : ∀ w, new w → accept w → old w ∨ ¬ old w) :
    (∀ w, old w → accept w → Q w) ∧
      ((∀ w, old w ∨ new w → accept w → Q w) ↔
        ∀ w, new w ∧ ¬ old w → accept w → Q w) := by
  have prior : ∀ w, old w → accept w → Q w := fun w h a => entails w (sound w h a)
  refine ⟨prior,fun h w ha => h w (Or.inr ha.1),?_⟩
  intro h w hw a
  cases hw with
  | inl o => exact prior w o a
  | inr n => exact (decideOld w n a).elim (fun o => prior w o a) (fun no => h w ⟨n,no⟩ a)

theorem routeRule_iff_excludedMiddle : RouteRule ↔ ∀ p : Prop, p ∨ ¬ p := by
  constructor
  · intro rule p
    let lift := rule Unit (fun _ => p) (fun _ => p ∨ ¬ p) (fun _ => True)
      (fun _ => p) (fun _ => True) (fun _ hp => Or.inl hp) (fun _ hp _ => hp)
    exact (lift.2.mpr (fun _ h _ => Or.inr h.2)) () (Or.inr True.intro) True.intro
  · intro em W P Q accept old new entails sound
    exact route_domain_change P Q accept old new entails sound (fun w _ _ => em (old w))

/-- On unrestricted predicates the delta test still gives double-negated
safety across the enlarged domain. -/
theorem route_double_negated {W : Type u} {Q accept old new : W → Prop}
    (prior : ∀ w, old w → accept w → Q w)
    (delta : ∀ w, new w ∧ ¬ old w → accept w → Q w) :
    ∀ w, old w ∨ new w → accept w → ¬ ¬ Q w := by
  intro w hw a denied
  cases hw with
  | inl h => exact denied (prior w h a)
  | inr h => exact denied (delta w ⟨h, fun o => denied (prior w o a)⟩ a)

/-- Checking all newly presented worlds suffices constructively even with
undecidable overlap. -/
theorem route_whole_new {W : Type u} {Q accept old new : W → Prop}
    (prior : ∀ w, old w → accept w → Q w) :
    (∀ w, old w ∨ new w → accept w → Q w) ↔ ∀ w, new w → accept w → Q w :=
  ⟨fun h w hn => h w (Or.inr hn), fun h w hw a =>
    hw.elim (fun ho => prior w ho a) (fun hn => h w hn a)⟩

end Edition.Reports

#print axioms Edition.Reports.Action
#print axioms Edition.Reports.Action.Fixed
#print axioms Edition.Reports.Action.Natural
#print axioms Edition.Reports.Action.independent
#print axioms Edition.Reports.Action.orbit
#print axioms Edition.Reports.Action.orbit_unique
#print axioms Edition.Reports.Action.orbit_natural
#print axioms Edition.Reports.Action.evaluation_transport
#print axioms Edition.Reports.Action.natural_graph
#print axioms Edition.Reports.complete_transport
#print axioms Edition.Reports.empty_complete
#print axioms Edition.Reports.Reading
#print axioms Edition.Reports.Reading.Agrees
#print axioms Edition.Reports.Reading.agrees_refl
#print axioms Edition.Reports.Reading.agrees_symm
#print axioms Edition.Reports.Reading.agrees_trans
#print axioms Edition.Reports.Reading.atGround
#print axioms Edition.Reports.Reading.three_readings_descend
#print axioms Edition.Reports.Episode
#print axioms Edition.Reports.episode_iff
#print axioms Edition.Reports.image
#print axioms Edition.Reports.plural_report
#print axioms Edition.Reports.report_ext
#print axioms Edition.Reports.inference_norms
#print axioms Edition.Reports.fibre
#print axioms Edition.Reports.factor_on_image
#print axioms Edition.Reports.calibration_factors
#print axioms Edition.Reports.profileSetoid
#print axioms Edition.Reports.empirical_descent

#print axioms Edition.Reports.Action.graph_fixed_iff
#print axioms Edition.Reports.higher_answer
#print axioms Edition.Reports.reference_class_family
#print axioms Edition.Reports.RouteRule
#print axioms Edition.Reports.route_domain_change
#print axioms Edition.Reports.routeRule_iff_excludedMiddle
#print axioms Edition.Reports.route_double_negated
#print axioms Edition.Reports.route_whole_new
