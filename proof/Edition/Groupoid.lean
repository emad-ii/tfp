import Edition.RelationalMethod

/-! Induced report categories, explicit representatives, and split dependent descent. -/
set_option genInjectivity false
namespace Edition.Groupoid
universe u v w t s

structure Category (X : Type u) where
  Hom : X → X → Type v
  id : (x : X) → Hom x x
  seq : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  id_seq : ∀ {x y} (f : Hom x y), seq (id x) f = f
  seq_id : ∀ {x y} (f : Hom x y), seq f (id y) = f
  assoc : ∀ {x y z t} (f : Hom x y) (g : Hom y z) (h : Hom z t), seq (seq f g) h = seq f (seq g h)

structure Group (X : Type u) extends Category.{u,v} X where
  inv : ∀ {x y}, Hom x y → Hom y x
  seq_inv : ∀ {x y} (f : Hom x y), seq f (inv f) = id x
  inv_seq : ∀ {x y} (f : Hom x y), seq (inv f) f = id y

structure Map {X : Type u} {Y : Type w} (C : Category.{u,v} X) (D : Category.{w,t} Y) where
  obj : X → Y
  arrow : ∀ {x y}, C.Hom x y → D.Hom (obj x) (obj y)
  onId : ∀ x, arrow (C.id x) = D.id (obj x)
  onSeq : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z), arrow (C.seq f g) = D.seq (arrow f) (arrow g)

def induced {D : Type u} {R : Type w} (G : Group.{u,v} D) (q : R → D) : Group.{w,v} R where
  Hom x y := G.Hom (q x) (q y)
  id x := G.id (q x)
  seq f g := G.seq f g
  id_seq f := G.id_seq f
  seq_id f := G.seq_id f
  assoc f g h := G.assoc f g h
  inv f := G.inv f
  seq_inv f := G.seq_inv f
  inv_seq f := G.inv_seq f

def inclusion {D : Type u} {R : Type w} (G : Group.{u,v} D) (q : R → D) :
    Map (induced G q).toCategory G.toCategory where
  obj := q
  arrow f := f
  onId _ := rfl
  onSeq _ _ := rfl

def FullyFaithful {X : Type u} {Y : Type w} {C : Category.{u,v} X} {D : Category.{w,t} Y}
    (F : Map C D) : Prop := ∀ x y (h : D.Hom (F.obj x) (F.obj y)),
      ∃ f : C.Hom x y, F.arrow f = h ∧ ∀ g, F.arrow g = h → g = f

def EssentialCoverage {X : Type u} {Y : Type w} {C : Group.{u,v} X} {D : Group.{w,t} Y}
    (F : Map C.toCategory D.toCategory) : Prop := ∀ y, ∃ x, Nonempty (D.Hom (F.obj x) y)

theorem inclusion_fully_faithful {D : Type u} {R : Type w} (G : Group.{u,v} D) (q : R → D) :
    FullyFaithful (inclusion G q) :=
  fun _ _ h => ⟨h,rfl,fun _ e => e⟩

/-- This is the property of being fully faithful and essentially surjective.
The inherited Hom types contain all target isomorphisms and stabilizers. -/
theorem full_groupoid_report_iff {D : Type u} {R : Type w} (G : Group.{u,v} D) (q : R → D) :
    (FullyFaithful (inclusion G q) ∧ EssentialCoverage (C := induced G q) (D := G) (inclusion G q)) ↔
      ∀ d, ∃ r, Nonempty (G.Hom (q r) d) :=
  ⟨And.right,fun h => ⟨inclusion_fully_faithful G q,h⟩⟩

/-- Representative objects and comparison arrows supplied as data. -/
structure Representatives {D : Type u} {R : Type w} (G : Group.{u,v} D) (q : R → D) where
  pick : D → R
  edge : ∀ d, G.Hom (q (pick d)) d

def inverseArrow {D : Type u} {R : Type w} {G : Group.{u,v} D} {q : R → D}
    (rep : Representatives G q) {x y} (f : G.Hom x y) :
    (induced G q).Hom (rep.pick x) (rep.pick y) :=
  G.seq (rep.edge x) (G.seq f (G.inv (rep.edge y)))

private theorem cancelLeft {D : Type u} (G : Group.{u,v} D) {x y z}
    (a : G.Hom x y) (b : G.Hom y z) : G.seq (G.inv a) (G.seq a b) = b := by
  rw [← G.assoc, G.inv_seq, G.id_seq]

def inverseMap {D : Type u} {R : Type w} {G : Group.{u,v} D} {q : R → D} (rep : Representatives G q) :
    Map G.toCategory (induced G q).toCategory where
  obj := rep.pick
  arrow := inverseArrow rep
  onId x := by
    change G.seq (rep.edge x) (G.seq (G.id x) (G.inv (rep.edge x))) = G.id _
    rw [G.id_seq,G.seq_inv]
  onSeq {x y z} f g := by
    change G.seq (rep.edge x) (G.seq (G.seq f g) (G.inv (rep.edge z))) =
      G.seq (G.seq (rep.edge x) (G.seq f (G.inv (rep.edge y))))
        (G.seq (rep.edge y) (G.seq g (G.inv (rep.edge z))))
    rw [G.assoc f g _,G.assoc (rep.edge x) _ _,G.assoc f (G.inv (rep.edge y)) _,cancelLeft]

private theorem cancelRight {D : Type u} (G : Group.{u,v} D) {p q x y}
    (a : G.Hom p x) (b : G.Hom q y) (f : G.Hom x y) :
    G.seq (G.seq a (G.seq f (G.inv b))) b = G.seq a f := by
  rw [G.assoc a _ b,G.assoc f _ b,G.inv_seq,G.seq_id]

/-- Counit components compare inclusion after the inverse to the original
object, and commute with every target arrow. -/
theorem counit_natural {D : Type u} {R : Type w} {G : Group.{u,v} D} {q : R → D}
    (rep : Representatives G q) {x y} (f : G.Hom x y) :
    G.seq ((inverseMap rep).arrow f) (rep.edge y) = G.seq (rep.edge x) f :=
  cancelRight G (rep.edge x) (rep.edge y) f

/-- Unit components are inverses of the corresponding comparison arrows. -/
theorem unit_natural {D : Type u} {R : Type w} {G : Group.{u,v} D} {q : R → D}
    (rep : Representatives G q) {r s : R} (g : (induced G q).Hom r s) :
    G.seq g (G.inv (rep.edge (q s))) = G.seq (G.inv (rep.edge (q r))) ((inverseMap rep).arrow g) := by
  change _ = G.seq (G.inv _) (G.seq _ _)
  rw [cancelLeft]

theorem triangle_inclusion {D : Type u} {R : Type w} {G : Group.{u,v} D} {q : R → D}
    (rep : Representatives G q) (r : R) :
    G.seq (G.inv (rep.edge (q r))) (rep.edge (q r)) = G.id (q r) := G.inv_seq _

theorem triangle_inverse {D : Type u} {R : Type w} {G : Group.{u,v} D} {q : R → D}
    (rep : Representatives G q) (d : D) :
    (induced G q).seq (G.inv (rep.edge (q (rep.pick d)))) ((inverseMap rep).arrow (rep.edge d)) =
      (induced G q).id (rep.pick d) := by
  change G.seq (G.inv _) (G.seq _ (G.seq _ _)) = G.id _
  rw [cancelLeft,G.seq_inv]

structure Split {X : Type u} {D : Type w} (q : X → D) where
  pick : D → X
  right : ∀ d, q (pick d) = d

open Foundation.RelationalMethod

def descend {X : Type u} {D : Type v} {F : D → Type w} {q : X → D} (s : Split q)
    (r : (x : X) → F (q x)) (d : D) : F d := s.right d ▸ r (s.pick d)

theorem descend_spec {X : Type u} {D : Type v} {F : D → Type w} {q : X → D} (s : Split q)
    (r : (x : X) → F (q x)) (inv : invariant q r) (x : X) : descend s r (q x) = r x :=
  ((graph_at q r inv x _).mp ⟨s.pick (q x),s.right (q x),rfl⟩).symm

private theorem inputUnique {X : Type u} {D : Type v} {F : D → Type w} {q : X → D}
    (onto : ∀ d, ∃ x, q x = d) (f g : (d : D) → F d)
    (agree : ∀ x, f (q x) = g (q x)) (d : D) : f d = g d := by
  obtain ⟨x,rfl⟩ := onto d
  exact agree x

theorem splitDescent {X : Type u} {D : Type v} {F : D → Type w} {q : X → D} (s : Split q)
    (r : (x : X) → F (q x)) :
    invariant q r ↔
      ∃ f : (d : D) → F d, (∀ x, f (q x) = r x) ∧
        ∀ g : (d : D) → F d, (∀ x, g (q x) = r x) → ∀ d, g d = f d := by
  constructor
  · intro h
    exact ⟨descend s r,descend_spec s r h,fun g agree =>
      inputUnique (q := q) (fun d => ⟨s.pick d,s.right d⟩) _ _
        (fun x => (agree x).trans (descend_spec s r h x).symm)⟩
  · rintro ⟨f,spec,_⟩ x y e
    have transport {a b : D} (h : a = b) : HEq (f a) (f b) := by cases h; rfl
    exact (heq_of_eq (spec x).symm).trans ((transport e).trans (heq_of_eq (spec y)))

/-- The identity action law suffices for descent, even in a category with
noninvertible arrows. Arrow compatibility itself is tested on every arrow. -/
structure Family {D : Type u} (C : Category.{u,v} D) where
  obj : D → Type w
  act : ∀ {x y}, C.Hom x y → obj x → obj y
  onId : ∀ x a, act (C.id x) a = a
  onSeq : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z) a, act (C.seq f g) a = act g (act f a)

def Natural {D : Type u} {C : Category.{u,v} D} (F : Family.{u,v,w} C)
    (s : ∀ x, F.obj x) : Prop := ∀ {x y} (f : C.Hom x y), F.act f (s x) = s y

private def eqArrow {D : Type u} (C : Category.{u,v} D) {x y} (e : x = y) : C.Hom x y := e ▸ C.id x

private theorem eqArrow_heq {D : Type u} {C : Category.{u,v} D} (F : Family.{u,v,w} C)
    {x y} (e : x = y) (z : F.obj x) : HEq z (F.act (eqArrow C e) z) := by
  cases e
  exact heq_of_eq (F.onId _ _).symm

theorem presentation_naturality_iff {D : Type u} {C : Category.{u,v} D} (F : Family.{u,v,w} C)
    {X : Type t} {q : X → D} (s : Split q) (r : ∀ x, F.obj (q x)) :
    (∀ x y (g : C.Hom (q x) (q y)), F.act g (r x) = r y) ↔
    ∃ f : (d : D) → F.obj d, Natural F f ∧ (∀ x, f (q x) = r x) ∧
      ∀ g : (d : D) → F.obj d, (∀ x, g (q x) = r x) → ∀ d, g d = f d := by
  constructor
  · intro compatible
    have inv : invariant q r := fun x y e => (eqArrow_heq F e _).trans (heq_of_eq (compatible x y _))
    have spec := descend_spec s r inv
    refine ⟨descend s r,?_,spec,fun g agree => inputUnique (q := q) (fun d => ⟨s.pick d,s.right d⟩)
      _ _ (fun x => (agree x).trans (spec x).symm)⟩
    intro a b h
    have onto (d : D) : ∃ x, q x = d := ⟨s.pick d,s.right d⟩
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    rw [spec x,spec y]
    exact compatible _ _ _
  · rintro ⟨f,nat,spec,_⟩ x y h
    rw [← spec x,← spec y]
    exact nat h

/-- Uniform data-valued choice at one universe. -/
abbrev Choose := (A : Type u) → Nonempty A → A

abbrev SplitAll := (X D : Type u) → (q : X → D) → (∀ d, ∃ x, q x = d) → Split q

def splitAllOfChoice (choose : Choose.{u}) : SplitAll.{u} :=
  fun X _ q onto =>
    let lift := fun d => choose {x : X // q x = d} ((onto d).elim fun x h => ⟨⟨x,h⟩⟩)
    ⟨fun d => (lift d).val, fun d => (lift d).property⟩

def choiceOfSplitAll (split : SplitAll.{u}) : Choose.{u} :=
  fun A h => (split A PUnit (fun _ => PUnit.unit)
    (fun d => h.elim fun a => ⟨a,by cases d; rfl⟩)).pick PUnit.unit

/-- Data-level replacement for total single-valued dependent relations. -/
abbrev UniqueChoice := (D : Type u) → (F : D → Type u) → (T : (d : D) → F d → Prop) →
  (∀ d, ∃ a, T d a ∧ ∀ b, T d b → b = a) →
  {g : (d : D) → F d // ∀ d, T d (g d)}

/-- The uniform operation returning the actual factor and its equation.
The surjectivity argument lives in Prop. -/
abbrev MereDescent := (X D : Type u) → (F : D → Type u) → (q : X → D) →
  (∀ d, ∃ x, q x = d) → (r : (x : X) → F (q x)) → invariant q r →
  {g : (d : D) → F d // ∀ x, g (q x) = r x}

def descentOfUniqueChoice (pick : UniqueChoice.{u}) : MereDescent.{u} :=
  fun _ D F q onto r inv =>
    let g := pick D F (graph q r) (graph_unique_everywhere q r onto inv)
    ⟨g.val,fun x => ((graph_at q r inv x _).mp (g.property (q x))).symm⟩

private abbrev WitnessSpace {D : Type u} {F : D → Type u} (T : (d : D) → F d → Prop) :=
  (d : D) × {a : F d // T d a}

private theorem witness_onto {D : Type u} {F : D → Type u} (T : (d : D) → F d → Prop)
    (h : ∀ d, ∃ a, T d a ∧ ∀ b, T d b → b = a) (d : D) :
    ∃ x : WitnessSpace T, x.1 = d := by
  obtain ⟨a,ha,_⟩ := h d
  exact ⟨⟨d,⟨a,ha⟩⟩,rfl⟩

private theorem witness_coherent {D : Type u} {F : D → Type u} (T : (d : D) → F d → Prop)
    (h : ∀ d, ∃ a, T d a ∧ ∀ b, T d b → b = a) :
    invariant (A := F) (fun x : WitnessSpace T => x.1) (fun x => x.2.val) := by
  rintro ⟨d,a⟩ ⟨e,b⟩ same
  change d = e at same
  subst e
  obtain ⟨v,_,only⟩ := h d
  exact heq_of_eq ((only a.val a.property).trans (only b.val b.property).symm)

private theorem valueOfFactor {D : Type u} {F : D → Type u} (T : (d : D) → F d → Prop)
    (h : ∀ d, ∃ a, T d a ∧ ∀ b, T d b → b = a)
    (g : (d : D) → F d) (spec : ∀ x : WitnessSpace T, g x.1 = x.2.val) (d : D) : T d (g d) := by
  obtain ⟨a,ha,_⟩ := h d
  have agrees : g d = a := spec ⟨d,⟨a,ha⟩⟩
  exact agrees.symm ▸ ha

def uniqueChoiceOfDescent (lift : MereDescent.{u}) : UniqueChoice.{u} :=
  fun D F T h =>
    let g := lift (WitnessSpace T) D F Sigma.fst (witness_onto T h) (fun x => x.2.val) (witness_coherent T h)
    ⟨g.val,valueOfFactor T h g.val g.property⟩

/-- The release asserts existence in Prop. These two schemas have the same
quantifiers and do not extract a data-valued operator from that existence. -/
def RelationalChoice : Prop := ∀ (D : Type u) (F : D → Type u) (T : (d : D) → F d → Prop),
  (∀ d, ∃ a, T d a ∧ ∀ b, T d b → b = a) → ∃ g : (d : D) → F d, ∀ d, T d (g d)

def GlobalFactorExists : Prop := ∀ (X D : Type u) (F : D → Type u) (q : X → D),
  (∀ d, ∃ x, q x = d) → ∀ r : (x : X) → F (q x), invariant q r →
  ∃ g : (d : D) → F d, ∀ x, g (q x) = r x

theorem globalFactorExists_iff : GlobalFactorExists.{u} ↔ RelationalChoice.{u} := by
  constructor
  · intro lift D F T h
    obtain ⟨g,spec⟩ := lift (WitnessSpace T) D F Sigma.fst (witness_onto T h)
      (fun x => x.2.val) (witness_coherent T h)
    exact ⟨g,valueOfFactor T h g spec⟩
  · intro select X D F q onto r inv
    obtain ⟨f,hf⟩ := select D F (graph q r) (graph_unique_everywhere q r onto inv)
    exact ⟨f,fun x => ((graph_at q r inv x _).mp (hf (q x))).symm⟩

/-- Coverage-to-representatives is strictly a data-valued request. The
input and arrow universes below are both u. -/
abbrev SplitReports := (D R : Type u) → (G : Group.{u,u} D) → (q : R → D) →
  (∀ d, ∃ r, Nonempty (G.Hom (q r) d)) → Representatives G q

def splitReportsOfChoice (pick : Choose.{u}) : SplitReports.{u} :=
  fun D R G q cover =>
    let selected (d : D) := pick ((r : R) × G.Hom (q r) d)
      ((cover d).elim fun r h => h.elim fun e => ⟨⟨r,e⟩⟩)
    ⟨fun d => (selected d).1,fun d => (selected d).2⟩

private def terminal : Group.{u,u} PUnit.{u+1} where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  seq _ _ := PUnit.unit
  id_seq f := by cases f; rfl
  seq_id f := by cases f; rfl
  assoc _ _ _ := rfl
  inv _ := PUnit.unit
  seq_inv _ := rfl
  inv_seq _ := rfl

def choiceOfSplitReports (split : SplitReports.{u}) : Choose.{u} :=
  fun A h => (split PUnit A terminal (fun _ => PUnit.unit)
    (fun _ => h.elim fun a => ⟨a,⟨PUnit.unit⟩⟩)).pick PUnit.unit

end Edition.Groupoid
#print axioms Edition.Groupoid.Category
#print axioms Edition.Groupoid.Group
#print axioms Edition.Groupoid.Map
#print axioms Edition.Groupoid.induced
#print axioms Edition.Groupoid.inclusion
#print axioms Edition.Groupoid.FullyFaithful
#print axioms Edition.Groupoid.EssentialCoverage
#print axioms Edition.Groupoid.inclusion_fully_faithful
#print axioms Edition.Groupoid.full_groupoid_report_iff
#print axioms Edition.Groupoid.Representatives
#print axioms Edition.Groupoid.inverseArrow
#print axioms Edition.Groupoid.inverseMap
#print axioms Edition.Groupoid.counit_natural
#print axioms Edition.Groupoid.unit_natural
#print axioms Edition.Groupoid.triangle_inclusion
#print axioms Edition.Groupoid.triangle_inverse
#print axioms Edition.Groupoid.Split
#print axioms Edition.Groupoid.descend
#print axioms Edition.Groupoid.descend_spec
#print axioms Edition.Groupoid.splitDescent
#print axioms Edition.Groupoid.Family
#print axioms Edition.Groupoid.Natural
#print axioms Edition.Groupoid.presentation_naturality_iff
#print axioms Edition.Groupoid.Choose
#print axioms Edition.Groupoid.SplitAll
#print axioms Edition.Groupoid.splitAllOfChoice
#print axioms Edition.Groupoid.choiceOfSplitAll
#print axioms Edition.Groupoid.UniqueChoice
#print axioms Edition.Groupoid.MereDescent
#print axioms Edition.Groupoid.descentOfUniqueChoice
#print axioms Edition.Groupoid.uniqueChoiceOfDescent
#print axioms Edition.Groupoid.SplitReports
#print axioms Edition.Groupoid.splitReportsOfChoice
#print axioms Edition.Groupoid.choiceOfSplitReports
#print axioms Edition.Groupoid.RelationalChoice
#print axioms Edition.Groupoid.GlobalFactorExists
#print axioms Edition.Groupoid.globalFactorExists_iff
