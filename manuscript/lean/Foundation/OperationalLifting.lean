import Foundation.BooleanCascade

/-! # Lifting Boolean episodes to the scalar calculus

The scalar operation is an extension of the realised readout, not a supplied
numerical product. Section richness gives continuity; joint richness gives
global Boolean identities. The rational disjoint join and distributivity then
prove strictness of the nondegenerate sections.
-/

namespace Foundation.OperationalLifting
open Set Foundation.Probability Foundation.ProbabilityExtensions
open scoped unitInterval

private theorem closed_from_dense {S : Type*} [TopologicalSpace S] {D : Set S}
    (dense : Dense D) (x : S) {p : S → Prop} (closed : IsClosed {t | p t})
    (onDense : ∀ t ∈ D, p t) : p x :=
  closed.closure_subset (closure_mono onDense (dense x))

/-- Local operational data. A total representative on the closed square is
named, with readout and comparison certificates. Neither associativity,
absorption, strictness, nor numerical multiplication is a field. -/
structure Raw (E : Type*) [BooleanAlgebra E] where
  grid : RefinementGrid unitInterval
  join : PartialJoin grid
  contexts : Set E
  read : contexts → E → unitInterval
  op : unitInterval → unitInterval → unitInterval
  top : ∀ c, read c ⊤ = ⊤
  next : ∀ c a, read c a ≠ ⊥ → c.val ⊓ a ∈ contexts
  meet : ∀ c a b h, read c (a ⊓ b) = op (read c a) (read ⟨c.val ⊓ a, next c a h⟩ b)
  union : ∀ c a b, Disjoint a b → (read c a,read c b,read c (a ⊔ b)) ∈ join.graph
  left_mono : ∀ y, Monotone (fun x => op x y)
  right_mono : ∀ x, Monotone (op x)
  left_rich : ∀ y, DenseSectionRange (fun x => (op x y).val)
  right_rich : ∀ x, DenseSectionRange (fun y => (op x y).val)

namespace Raw
variable {E : Type*} [BooleanAlgebra E] (R : Raw E)

def after (c : R.contexts) (a : E) (h : R.read c a ≠ ⊥) : R.contexts :=
  ⟨c.val ⊓ a, R.next c a h⟩

theorem meet_after (c : R.contexts) (a b : E) (h : R.read c a ≠ ⊥) :
    R.read c (a ⊓ b) = R.op (R.read c a) (R.read (R.after c a h) b) :=
  R.meet c a b h

/-- §9.3 supplies continuity from the actual monotone section data. -/
theorem continuous_op : Continuous (fun p : unitInterval × unitInterval => R.op p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_of_operational_richness zero_le_one R.left_mono R.right_mono
    R.left_rich R.right_rich

/-- Empty-event reading already follows from disjoint union. -/
theorem read_bot (c : R.contexts) : R.read c ⊥ = ⊥ := by
  have e := R.join.graph_iff.mp (R.union c ⊥ ⊤ disjoint_bot_left)
  rw [bot_sup_eq] at e
  apply R.grid.strictMono_coordinate.injective
  have hb := congrArg Subtype.val (PartialJoin.calibration R.grid).map_bot
  change R.grid.coordinate (⊥ : unitInterval) = 0 at hb
  rw [hb]
  linarith

/-- Inclusion order itself is preserved because Boolean differences
supply the remainder, whose calibrated disjoint contribution is nonnegative. -/
theorem event_mono (c : R.contexts) : Monotone (R.read c) := by
  intro a b hab
  have h := R.join.graph_iff.mp (R.union c a (b \ a) disjoint_sdiff_self_right)
  rw [sup_sdiff_self,sup_eq_right.mpr hab] at h
  apply R.grid.strictMono_coordinate.le_iff_le.mp
  linarith [(R.grid.coordinate_mem (R.read c (b \ a))).1]

/-- In a null event the joint reading has to vanish. No refined
conditional is evaluated in this proof. -/
theorem null_joint (c : R.contexts) (a b : E) (h : R.read c a = ⊥) :
    R.read c (a ⊓ b) = ⊥ := by
  apply le_antisymm _ bot_le
  exact (R.event_mono c inf_le_left).trans_eq h

def nestedAssoc : Set (unitInterval × unitInterval × unitInterval) :=
  {t | ∃ (c : R.contexts) (a b d : E) (ha : R.read c a ≠ ⊥)
    (hb : R.read (R.after c a ha) b ≠ ⊥) (_ : R.read c (a ⊓ b) ≠ ⊥),
    t = (R.read c a, R.read (R.after c a ha) b, R.read (R.after (R.after c a ha) b hb) d)}

def positiveLetters : Set unitInterval :=
  {x | ∃ (c : R.contexts) (a : E), R.read c a ≠ ⊥ ∧ x = R.read c a}

theorem dense_positive_letters (dense : Dense R.nestedAssoc) :
    Dense R.positiveLetters := by
  intro x
  have ht : (x,(⊥ : unitInterval),(⊥ : unitInterval)) ∈ closure R.nestedAssoc := dense _
  have him := mem_closure_image continuous_fst.continuousAt ht
  apply closure_mono _ him
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨c,a,b,d,ha,hb,hab,rfl⟩ := ht
  exact ⟨c,a,ha,rfl⟩

/-- Both ways of recording the three-way refinement refer to the same
Boolean context, so associativity holds for the observed numerical triples. -/
theorem assoc_at_realised {t : unitInterval × unitInterval × unitInterval}
    (ht : t ∈ R.nestedAssoc) :
    R.op (R.op t.1 t.2.1) t.2.2 = R.op t.1 (R.op t.2.1 t.2.2) := by
  obtain ⟨c,a,b,d,ha,hb,hab,rfl⟩ := ht
  have he : R.after c (a ⊓ b) hab = R.after (R.after c a ha) b hb := by
    apply Subtype.ext
    exact (inf_assoc c.val a b).symm
  dsimp only
  rw [← R.meet_after c a b ha, ← he, ← R.meet_after c (a ⊓ b) d hab, inf_assoc,
    R.meet_after c a (b ⊓ d) ha, R.meet_after (R.after c a ha) b d hb, he]

theorem assoc_of_dense (dense : Dense R.nestedAssoc) :
    ∀ x y z, R.op (R.op x y) z = R.op x (R.op y z) := by
  intro x y z
  refine closed_from_dense dense (x,y,z) (isClosed_eq ?_ ?_) (fun _ => R.assoc_at_realised)
  · exact R.continuous_op.comp
      ((R.continuous_op.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  · exact R.continuous_op.comp
      (continuous_fst.prodMk (R.continuous_op.comp continuous_snd))

/-- Top and bottom are fixed by the real top/bottom event tests, then by
density over the entire scale. Left absorption needs no reading in a null
context: monotonicity and the right unit already force it. -/
theorem endpoints_of_dense (dense : Dense R.nestedAssoc) :
    (∀ x, R.op x ⊤ = x) ∧ (∀ x, R.op ⊤ x = x) ∧
    (∀ x, R.op x ⊥ = ⊥) ∧ (∀ x, R.op ⊥ x = ⊥) := by
  have section_right (y : unitInterval) : Continuous (fun x => R.op x y) :=
    R.continuous_op.comp (continuous_id.prodMk continuous_const)
  have section_left (x : unitInterval) : Continuous (R.op x) :=
    R.continuous_op.comp (continuous_const.prodMk continuous_id)
  have h := R.dense_positive_letters dense
  have ru (x : unitInterval) : R.op x ⊤ = x := by
    refine closed_from_dense h x (p := fun t => R.op t ⊤ = t) (isClosed_eq (section_right ⊤) continuous_id) ?_
    rintro _ ⟨c,a,ha,rfl⟩
    simpa only [inf_top_eq, R.top] using (R.meet_after c a ⊤ ha).symm
  have lu (x : unitInterval) : R.op ⊤ x = x := by
    refine closed_from_dense h x (p := fun t => R.op ⊤ t = t) (isClosed_eq (section_left ⊤) continuous_id) ?_
    rintro _ ⟨c,a,_,rfl⟩
    have ht : R.read c ⊤ ≠ ⊥ := by rw [R.top]; exact top_ne_bot
    have he : R.after c ⊤ ht = c := by
      apply Subtype.ext
      exact inf_top_eq c.val
    simpa only [top_inf_eq, R.top, he] using (R.meet_after c ⊤ a ht).symm
  have rz (x : unitInterval) : R.op x ⊥ = ⊥ := by
    refine closed_from_dense h x (p := fun t => R.op t ⊥ = ⊥) (isClosed_eq (section_right ⊥) continuous_const) ?_
    rintro _ ⟨c,a,ha,rfl⟩
    simpa only [inf_bot_eq, R.read_bot] using (R.meet_after c a ⊥ ha).symm
  exact ⟨ru,lu,rz,fun x => le_antisymm ((R.right_mono ⊥ le_top).trans_eq (ru ⊥)) bot_le⟩

/-- Distributivity witnesses refine into one *common* non-null context
before the two disjoint events are read. -/
def nestedDisjoint : Set (unitInterval × unitInterval × unitInterval) :=
  {t | ∃ (c : R.contexts) (z a b : E) (hz : R.read c z ≠ ⊥),
    Disjoint a b ∧ t = (R.read c z, R.read (R.after c z hz) a, R.read (R.after c z hz) b)}

theorem distribute_at_realised {t : unitInterval × unitInterval × unitInterval}
    (ht : t ∈ R.nestedDisjoint) :
    (t.2.1,t.2.2) ∈ R.join.domain ∧
      (R.op t.1 t.2.1,R.op t.1 t.2.2,R.op t.1 (R.join.join t.2.1 t.2.2)) ∈ R.join.graph := by
  obtain ⟨c,z,a,b,hz,hab,rfl⟩ := ht
  let after := R.after c z hz
  have hf : (R.read after a,R.read after b,R.read after (a ⊔ b)) ∈ R.join.graph :=
    R.union after a b hab
  have hl : R.join.join (R.read after a) (R.read after b) = R.read after (a ⊔ b) := hf.2
  have hc := R.union c (z ⊓ a) (z ⊓ b) (hab.mono inf_le_right inf_le_right)
  rw [← inf_sup_left, R.meet_after c z a hz, R.meet_after c z b hz,
    R.meet_after c z (a ⊔ b) hz, ← hl] at hc
  exact ⟨hf.1,hc⟩

theorem distribute_of_dense
    (dense : ∀ z x y, (x,y) ∈ R.join.domain → (z,x,y) ∈ closure R.nestedDisjoint) :
    ∀ z x y, (x,y) ∈ R.join.domain →
      (R.op z x,R.op z y) ∈ R.join.domain ∧
        R.op z (R.join.join x y) = R.join.join (R.op z x) (R.op z y) := by
  let D : Set (unitInterval × unitInterval × unitInterval) := Prod.snd ⁻¹' R.join.domain
  let f (t : unitInterval × unitInterval × unitInterval) :=
    (R.op t.1 t.2.1, R.op t.1 t.2.2, R.op t.1 (R.join.join t.2.1 t.2.2))
  have fc₁ : Continuous (fun t : unitInterval × unitInterval × unitInterval => R.op t.1 t.2.1) :=
    R.continuous_op.comp (continuous_fst.prodMk continuous_snd.fst)
  have fc₂ : Continuous (fun t : unitInterval × unitInterval × unitInterval => R.op t.1 t.2.2) :=
    R.continuous_op.comp (continuous_fst.prodMk continuous_snd.snd)
  have fc₃ : ContinuousOn
      (fun t : unitInterval × unitInterval × unitInterval => R.op t.1 (R.join.join t.2.1 t.2.2)) D :=
    (R.continuous_op.continuousOn (s := Set.univ)).comp
      (continuous_fst.continuousOn.prodMk
        (R.join.cont.comp continuous_snd.continuousOn (fun _ h => h)))
      (fun _ _ => Set.mem_univ _)
  have fc : ContinuousOn f D := fc₁.continuousOn.prodMk (fc₂.continuousOn.prodMk fc₃)
  have hclosed : IsClosed (D ∩ f ⁻¹' R.join.graph) :=
    fc.preimage_isClosed_of_isClosed (R.join.closed.preimage continuous_snd) R.join.closed_graph
  have hs : R.nestedDisjoint ⊆ D ∩ f ⁻¹' R.join.graph := fun _ h => R.distribute_at_realised h
  intro z x y h
  have ht := hclosed.closure_subset (closure_mono hs (dense z x y h))
  exact ⟨ht.2.1,ht.2.2.symm⟩

/-- A short independent route to the probability product: in the additive
coordinate, each left-conjunction section is monotone and additive on
allowed sums. The scalar unit fixes its coefficient. No strictness or
numerical conjunction was assumed. -/
theorem product_on_cut (unit : ∀ x, R.op x ⊤ = x)
    (dist : ∀ z x y, (x,y) ∈ R.join.domain →
      (R.op z x,R.op z y) ∈ R.join.domain ∧
        R.op z (R.join.join x y) = R.join.join (R.op z x) (R.op z y))
    (z x : unitInterval) :
    R.grid.coordinate (R.op z x) = R.grid.coordinate z * R.grid.coordinate x := by
  let g := PartialJoin.calibration R.grid
  let F (r : ℝ) := R.grid.coordinate (R.op z (g.symm (projIcc (0 : ℝ) 1 zero_le_one r)))
  have FM : MonotoneOn F (Icc 0 1) := fun _ _ _ _ h =>
    R.grid.monotone_coordinate (R.right_mono z (g.symm.monotone (monotone_projIcc zero_le_one h)))
  have hg (a : ℝ) (ha : a ∈ Icc 0 1) : R.grid.coordinate (g.symm ⟨a,ha⟩) = a :=
    congrArg Subtype.val (g.apply_symm_apply ⟨a,ha⟩)
  have hF (a : ℝ) (ha : a ∈ Icc 0 1) : F a = R.grid.coordinate (R.op z (g.symm ⟨a,ha⟩)) := by
    dsimp [F]
    rw [projIcc_of_mem _ ha]
  have FA (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
      F (a+b) = F a + F b := by
    have ma : a ∈ Icc 0 1 := ⟨ha,by linarith⟩
    have mb : b ∈ Icc 0 1 := ⟨hb,by linarith⟩
    have mc : a+b ∈ Icc 0 1 := ⟨add_nonneg ha hb,h⟩
    rw [hF _ ma,hF _ mb,hF _ mc]
    have hj : (g.symm ⟨a,ma⟩,g.symm ⟨b,mb⟩,g.symm ⟨a+b,mc⟩) ∈ R.join.graph :=
      R.join.graph_iff.mpr (by rw [hg,hg,hg])
    have h0 : R.join.join (g.symm ⟨a,ma⟩) (g.symm ⟨b,mb⟩) = g.symm ⟨a+b,mc⟩ := hj.2
    obtain ⟨h1,h2⟩ := dist z _ _ hj.1
    rw [← h0,h2,R.join.joins_add h1]
  have Fu : F 1 = R.grid.coordinate z := by
    rw [hF 1 (by constructor <;> norm_num)]
    change R.grid.coordinate (R.op z (g.symm ⊤)) = _
    rw [g.symm.map_top,unit]
  have Fx : F (R.grid.coordinate x) = R.grid.coordinate (R.op z x) := by
    rw [hF _ (R.grid.coordinate_mem x)]
    change R.grid.coordinate (R.op z (g.symm (g x))) = _
    rw [g.symm_apply_apply]
  rw [← Fx,unit_cauchy FM FA (R.grid.coordinate_mem x),Fu]

/-- The exact rational disjoint calibration rules out flat spots in either
section with nonzero other factor. It says nothing about an absorbing
section, which is constant. -/
theorem strict_sections (unit : ∀ x, R.op x ⊤ = x)
    (dist : ∀ z x y, (x,y) ∈ R.join.domain →
      (R.op z x,R.op z y) ∈ R.join.domain ∧
        R.op z (R.join.join x y) = R.join.join (R.op z x) (R.op z y)) :
    (∀ {y}, (⊥ : unitInterval) < y → StrictMono (fun x => R.op x y)) ∧
    (∀ {x}, (⊥ : unitInterval) < x → StrictMono (R.op x)) := by
  have hb := congrArg Subtype.val (PartialJoin.calibration R.grid).map_bot
  change R.grid.coordinate (⊥ : unitInterval) = 0 at hb
  have pos {x : unitInterval} (h : ⊥ < x) : 0 < R.grid.coordinate x :=
    hb ▸ R.grid.strictMono_coordinate h
  constructor
  · intro y hy a b hab
    apply R.grid.strictMono_coordinate.lt_iff_lt.mp
    rw [R.product_on_cut unit dist a y,R.product_on_cut unit dist b y]
    exact mul_lt_mul_of_pos_right (R.grid.strictMono_coordinate hab) (pos hy)
  · intro x hx a b hab
    apply R.grid.strictMono_coordinate.lt_iff_lt.mp
    rw [R.product_on_cut unit dist x a,R.product_on_cut unit dist x b]
    exact mul_lt_mul_of_pos_left (R.grid.strictMono_coordinate hab) (pos hx)

/-- Just the degenerate pair in the same disjoint-realisation family
already gives a dense collection of positive first readings. -/
theorem dense_letters_of_disjoint
    (joint : ∀ z x y, (x,y) ∈ R.join.domain → (z,x,y) ∈ closure R.nestedDisjoint) :
    Dense R.positiveLetters := by
  have h0 := congrArg Subtype.val (PartialJoin.calibration R.grid).map_bot
  change R.grid.coordinate (⊥ : unitInterval) = 0 at h0
  have hpair : ((⊥ : unitInterval), (⊥ : unitInterval)) ∈ R.join.domain :=
    R.join.domain_iff.mpr (by rw [h0]; norm_num)
  intro x
  have ht := joint x ⊥ ⊥ hpair
  have hi := mem_closure_image continuous_fst.continuousAt ht
  apply closure_mono _ hi
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨c,z,a,b,hz,hab,rfl⟩ := ht
  exact ⟨c,z,hz,rfl⟩

theorem right_unit_of_disjoint
    (joint : ∀ z x y, (x,y) ∈ R.join.domain → (z,x,y) ∈ closure R.nestedDisjoint) :
    ∀ x, R.op x ⊤ = x := by
  intro x
  have cont : Continuous (fun y => R.op y ⊤) :=
    R.continuous_op.comp (continuous_id.prodMk continuous_const)
  refine closed_from_dense (R.dense_letters_of_disjoint joint) x
    (p := fun y => R.op y ⊤ = y) (isClosed_eq cont continuous_id) ?_
  rintro _ ⟨c,a,ha,rfl⟩
  simpa only [inf_top_eq,R.top] using (R.meet_after c a ⊤ ha).symm

/-- The same disjoint-realisation condition gives the smaller route:
derive the right unit and the distributive law once. The additive cut
then identifies raw conjunction with multiplication, so association,
both units, both absorbers and strictness all follow. No extra nested-meet
density premise is needed. -/
def operational_from_disjoint
    (joint : ∀ z x y, (x,y) ∈ R.join.domain → (z,x,y) ∈ closure R.nestedDisjoint) :
    BooleanCascade.Operational E := by
  have ru := R.right_unit_of_disjoint joint
  have dist := R.distribute_of_dense joint
  have prod := R.product_on_cut ru dist
  -- Keep the original grid, join and context projections visibly unchanged
  -- when this constructor is used by another proof.
  have sections := R.strict_sections ru dist
  have h0 := congrArg Subtype.val (PartialJoin.calibration R.grid).map_bot
  have h1 := congrArg Subtype.val (PartialJoin.calibration R.grid).map_top
  change R.grid.coordinate (⊥ : unitInterval) = 0 at h0
  change R.grid.coordinate (⊤ : unitInterval) = 1 at h1
  have inj := R.grid.strictMono_coordinate.injective
  have assoc (x y z : unitInterval) : R.op (R.op x y) z = R.op x (R.op y z) :=
    inj (by simp only [prod, mul_assoc])
  have lu (x : unitInterval) : R.op ⊤ x = x :=
    inj (by rw [prod,h1,one_mul])
  have rz (x : unitInterval) : R.op x ⊥ = ⊥ :=
    inj (by rw [prod,h0,mul_zero])
  exact
    { grid := R.grid
      join := R.join
      conj := ⟨R.op, R.continuous_op, assoc, ru, lu, rz, sections.1, sections.2⟩
      contexts := R.contexts
      read := R.read
      top := R.top
      mono := R.event_mono
      next := R.next
      meet := R.meet
      union := R.union
      distribute := dist }

/-- Compatibility with the original two-closure interface. The independent
direct association proof remains available as `assoc_of_dense`, but the
probability cascade does not need to invoke its hypothesis. -/
def operational (_nested : Dense R.nestedAssoc)
    (joint : ∀ z x y, (x,y) ∈ R.join.domain → (z,x,y) ∈ closure R.nestedDisjoint) :
    BooleanCascade.Operational E :=
  R.operational_from_disjoint joint

end Raw

#print axioms Raw.continuous_op
#print axioms Raw.read_bot
#print axioms Raw.event_mono
#print axioms Raw.null_joint
#print axioms Raw.assoc_at_realised
#print axioms Raw.assoc_of_dense
#print axioms Raw.endpoints_of_dense
#print axioms Raw.distribute_of_dense
#print axioms Raw.product_on_cut
#print axioms Raw.strict_sections
#print axioms Raw.dense_letters_of_disjoint
#print axioms Raw.right_unit_of_disjoint
#print axioms Raw.operational_from_disjoint
#print axioms Raw.operational
end Foundation.OperationalLifting
