import Foundation.ProbabilityExtensions
import Foundation.Method

/-!
# The conditional Boolean cascade

The local inputs are operations on an observed scalar scale: strict
associative conjunction, coherent equal subdivisions and a partial disjoint
join, and the way these operations read Boolean events. The output is the
probability coordinate. Neither numerical multiplication nor numerical
addition is supplied for the original readout.

An operation **on realised tuples** is earned by substitution. Passing to
unrealised tuples, turning Boolean identities into unrestricted scalar laws,
and requiring the stated order fidelity are separate obligations.
-/

namespace Foundation.BooleanCascade
open Set Foundation.Probability Foundation.ProbabilityExtensions
open scoped unitInterval

/-- D2 precisely on its observed domain. It identifies which comparisons
must be checked in the raw readout, with no operation on unobserved tuples
and no arbitrary values chosen there. -/
theorem realised_operation_iff {T S V : Type*} (inputs : T → S) (output : T → V) :
    (∀ t u, inputs t = inputs u → output t = output u) ↔
    ∃! op : range inputs → V, ∀ t, op ⟨inputs t, t, rfl⟩ = output t := by
  let q (t : T) : range inputs := ⟨inputs t,t,rfl⟩
  have onto : Function.Surjective q := by
    rintro ⟨_,t,rfl⟩
    exact ⟨t,rfl⟩
  change _ ↔ ∃! op : range inputs → V, ∀ t, op (q t) = output t
  refine Iff.trans ?_ (Method.invariant_iff_unique_descent (A := fun _ => V) q onto output)
  constructor
  · intro h t u eq
    exact heq_of_eq (h t u (congrArg Subtype.val eq))
  · intro h t u eq
    exact eq_of_heq (h t u (Subtype.ext eq))

/-- Marginal density does not turn an identity checked only on realised
pairs into an identity on the square. Two different continuous operations
can coincide on a set of jointly realised tuples whose marginals contain
every rational. This is the missing lifting obligation, not a counterexample
to the precisely scoped theorem below. -/
theorem marginally_dense_pairs_do_not_determine_continuous_law :
    DenseRange (fun q : ℚ => (q : ℝ)) ∧
      ∃ f g : ℝ × ℝ → ℝ, Continuous f ∧ Continuous g ∧
        (∀ q : ℚ, f (q,q) = g (q,q)) ∧ f ≠ g := by
  refine ⟨Rat.denseRange_cast, Prod.fst, Prod.snd, continuous_fst, continuous_snd,
    fun _ => rfl, ?_⟩
  intro h
  have he : (0 : ℝ) = 1 := congrFun h (0,1)
  norm_num at he

/-- Changing order-preserving coordinates transports the same marks. -/
def mapGrid (e : unitInterval ≃o unitInterval)
    (G : RefinementGrid unitInterval) : RefinementGrid unitInterval where
  mark := e ∘ G.mark
  ordered := e.strictMono.comp G.ordered
  least := fun x => e.le_symm_apply.mp (G.least (e.symm x))
  between := by
    intro x y hxy
    obtain ⟨q,hx,hy⟩ := G.between _ _ (e.symm.strictMono hxy)
    exact ⟨q, e.symm_apply_lt.mp hx, e.lt_symm_apply.mp hy⟩

/-- No Boolean proposition or admissible scalar pair is changed by the
conjunction regraduation. This is just conjugation of a partial graph. -/
def mapJoin (e : unitInterval ≃o unitInterval) {G : RefinementGrid unitInterval}
    (J : PartialJoin G) : PartialJoin (mapGrid e G) where
  domain := (fun p => (e.symm p.1,e.symm p.2)) ⁻¹' J.domain
  closed := J.closed.preimage ((e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd))
  down := fun h le => J.down h ⟨e.symm.monotone le.1, e.symm.monotone le.2⟩
  join := fun x y => e (J.join (e.symm x) (e.symm y))
  cont := e.continuous.comp_continuousOn (J.cont.comp
    ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd)).continuousOn (fun _ h => h))
  rational_domain := by
    intro a b
    change (e.symm (e (G.mark a)),e.symm (e (G.mark b))) ∈ J.domain ↔ _
    simpa only [e.symm_apply_apply] using J.rational_domain a b
  rational_join := by
    intro a b c h
    change e (J.join (e.symm (e (G.mark a))) (e.symm (e (G.mark b)))) = e (G.mark c)
    rw [e.symm_apply_apply,e.symm_apply_apply,J.rational_join a b c h]

@[simp] theorem mapJoin_domain_mk (e : unitInterval ≃o unitInterval)
    {G : RefinementGrid unitInterval} (J : PartialJoin G) (x y : unitInterval) :
    (e x,e y) ∈ (mapJoin e J).domain ↔ (x,y) ∈ J.domain := by
  change (e.symm (e x),e.symm (e y)) ∈ J.domain ↔ _
  simp only [e.symm_apply_apply]

@[simp] theorem mapJoin_join_mk (e : unitInterval ≃o unitInterval)
    {G : RefinementGrid unitInterval} (J : PartialJoin G) (x y : unitInterval) :
    (mapJoin e J).join (e x) (e y) = e (J.join x y) := by
  change e (J.join (e.symm (e x)) (e.symm (e y))) = _
  simp only [e.symm_apply_apply]

/-- Scalar distributivity transports from the two original operations.
The only new multiplication here is the output of §9.5. -/
theorem mapJoin_distributive {G : RefinementGrid unitInterval} (J : PartialJoin G)
    (op : unitInterval → unitInterval → unitInterval)
    (e : unitInterval ≃o unitInterval) (he : ∀ x y, e (op x y) = e x * e y)
    (distribute : ∀ z x y, (x,y) ∈ J.domain →
      (op z x,op z y) ∈ J.domain ∧ op z (J.join x y) = J.join (op z x) (op z y)) :
    (mapJoin e J).Distributive := by
  intro z x y h
  obtain ⟨z,rfl⟩ := e.surjective z
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨hf,hc⟩ := distribute z x y ((mapJoin_domain_mk e J x y).mp h)
  rw [mapJoin_join_mk, ← he z x, ← he z y, ← he z (J.join x y),
    mapJoin_join_mk, mapJoin_domain_mk]
  exact ⟨hf, congrArg e hc⟩

/-- Unregraduated Boolean readout and its operational laws. A context is
refined by actual Boolean meet. Unit and strict association are laws of the
represented conjunction, not a numerical multiplication assumption. -/
structure Readout (E : Type*) [BooleanAlgebra E] where
  grid : RefinementGrid unitInterval
  join : PartialJoin grid
  conj : IntervalProduct.Law unitInterval
  contexts : Set E
  read : contexts → E → unitInterval
  top : ∀ c, read c ⊤ = ⊤
  mono : ∀ c, Monotone (read c)
  next : ∀ c a, read c a ≠ ⊥ → c.val ⊓ a ∈ contexts
  meet : ∀ c a b h, read c (a ⊓ b) = conj.op (read c a) (read ⟨c.val ⊓ a, next c a h⟩ b)
  union : ∀ c a b, Disjoint a b → (read c a,read c b,read c (a ⊔ b)) ∈ join.graph
namespace Readout

variable {E : Type*} [BooleanAlgebra E] (B : Readout E)

/-- The jointly realised data needed by distributivity. The two disjoint
events are read in the same *refined* context, and the first component is
the reading of the event that supplied that context. -/
def nestedTuples : Set (unitInterval × unitInterval × unitInterval) :=
  {t | ∃ (c : B.contexts) (z a b : E) (hz : B.read c z ≠ ⊥),
    let after : B.contexts := ⟨c.val ⊓ z, B.next c z hz⟩
    Disjoint a b ∧ t = (B.read c z, B.read after a, B.read after b)}

/-- Boolean distributivity is already enough at jointly realised tuples.
There is no assertion yet about scalar inputs which have never co-occurred. -/
theorem distributivity_at_realised {t : unitInterval × unitInterval × unitInterval}
    (h : t ∈ B.nestedTuples) :
    (t.2.1,t.2.2) ∈ B.join.domain ∧
      (B.conj.op t.1 t.2.1,B.conj.op t.1 t.2.2,
        B.conj.op t.1 (B.join.join t.2.1 t.2.2)) ∈ B.join.graph := by
  obtain ⟨c,z,a,b,hz,hab,rfl⟩ := h
  let after : B.contexts := ⟨c.val ⊓ z, B.next c z hz⟩
  have hf : (B.read after a,B.read after b,B.read after (a ⊔ b)) ∈ B.join.graph :=
    B.union after a b hab
  have hl : B.join.join (B.read after a) (B.read after b) = B.read after (a ⊔ b) := hf.2
  have hn : Disjoint (z ⊓ a) (z ⊓ b) := hab.mono inf_le_right inf_le_right
  have hc := B.union c (z ⊓ a) (z ⊓ b) hn
  rw [← inf_sup_left, B.meet c z a hz, B.meet c z b hz, B.meet c z (a ⊔ b) hz, ← hl] at hc
  exact ⟨hf.1,hc⟩

/-- Concrete missing premise in D1–D3 as worded: density of *nested
triples on the valid graph*, not density of separate one-variable ranges.
With it, the distributive identity extends from actual Boolean episodes
to the entire partial scalar domain, including the zero and endpoint faces. -/
theorem distributivity_of_joint_realisation
    (dense : ∀ z x y, (x,y) ∈ B.join.domain → (z,x,y) ∈ closure B.nestedTuples) :
    ∀ z x y, (x,y) ∈ B.join.domain →
      (B.conj.op z x,B.conj.op z y) ∈ B.join.domain ∧
        B.conj.op z (B.join.join x y) = B.join.join (B.conj.op z x) (B.conj.op z y) := by
  let D : Set (unitInterval × unitInterval × unitInterval) :=
    (fun u => u.2) ⁻¹' B.join.domain
  let f (t : unitInterval × unitInterval × unitInterval) :=
    (B.conj.op t.1 t.2.1, B.conj.op t.1 t.2.2,
      B.conj.op t.1 (B.join.join t.2.1 t.2.2))
  have fc₁ : Continuous (fun t : unitInterval × unitInterval × unitInterval =>
      B.conj.op t.1 t.2.1) :=
    B.conj.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have fc₂ : Continuous (fun t : unitInterval × unitInterval × unitInterval =>
      B.conj.op t.1 t.2.2) :=
    B.conj.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  have fc₃ : ContinuousOn (fun t : unitInterval × unitInterval × unitInterval =>
      B.conj.op t.1 (B.join.join t.2.1 t.2.2)) D :=
    (B.conj.continuous.continuousOn (s := Set.univ)).comp
      (continuous_fst.continuousOn.prodMk
        (B.join.cont.comp continuous_snd.continuousOn (fun _ h => h)))
      (fun _ _ => Set.mem_univ _)
  have fc : ContinuousOn f D := fc₁.continuousOn.prodMk (fc₂.continuousOn.prodMk fc₃)
  have hclosed : IsClosed (D ∩ f ⁻¹' B.join.graph) := by
    convert fc.preimage_isClosed_of_isClosed (B.join.closed.preimage continuous_snd) B.join.closed_graph
      using 1
  have sub : B.nestedTuples ⊆ D ∩ f ⁻¹' B.join.graph :=
    fun _ h => B.distributivity_at_realised h
  intro z x y h
  have ht := hclosed.closure_subset (closure_mono sub (dense z x y h))
  exact ⟨ht.2.1,ht.2.2.symm⟩

end Readout

structure Operational (E : Type*) [BooleanAlgebra E] extends Readout E where
  distribute : ∀ z x y, (x,y) ∈ join.domain →
    (conj.op z x,conj.op z y) ∈ join.domain ∧
      conj.op z (join.join x y) = join.join (conj.op z x) (conj.op z y)

/-- Build the scalar calculus from genuine Boolean distributivity and joint
richness, rather than postulating scalar distributivity independently. -/
def Readout.withJointRealisation {E : Type*} [BooleanAlgebra E] (B : Readout E)
    (dense : ∀ z x y, (x,y) ∈ B.join.domain → (z,x,y) ∈ closure B.nestedTuples) : Operational E :=
  ⟨B,B.distributivity_of_joint_realisation dense⟩

namespace Operational
variable {E : Type*} [BooleanAlgebra E] (B : Operational E)

/-- §§9.1–9.2 on the exact operational interface: start with the original
conjunction, apply §9.5, transport the same partial join, then apply §9.6.
The final single scale determines the conditional formulas and is the unique
continuous normalized calibration respecting disjoint joins. -/
theorem conditional_probability :
    ∃ h : unitInterval ≃o unitInterval, Continuous h ∧
    (∀ c a b (ha : B.read c a ≠ ⊥),
      (h (B.read c (a ⊓ b))).val =
        (h (B.read c a)).val * (h (B.read ⟨c.val ⊓ a, B.next c a ha⟩ b)).val) ∧
    (∀ c a b, (h (B.read c (a ⊔ b))).val =
      (h (B.read c a)).val + (h (B.read c b)).val - (h (B.read c (a ⊓ b))).val) ∧
    (∀ c a, (h (B.read c aᶜ)).val = 1 - (h (B.read c a)).val) ∧
    (∀ c a b, B.read c a = ⊥ → (h (B.read c (a ⊓ b))).val = 0) ∧
    (∀ k : unitInterval → ℝ, Continuous k → k ⊤ = 1 →
      (∀ x y, (x,y) ∈ B.join.domain → k (B.join.join x y) = k x + k y) →
      ∀ x, k x = (h x).val) := by
  obtain ⟨e,_,e0,_,he⟩ := B.conj.multiplicative_representation
  let G := mapGrid e B.grid
  let J := mapJoin e B.join
  have hd : J.Distributive := mapJoin_distributive B.join B.conj.op e he B.distribute
  have hn : ∀ (c : B.contexts) a, 0 < G.coordinate (e (B.read c a)) → B.read c a ≠ ⊥ := by
    intro c a ha hz
    rw [hz,e0] at ha
    have he0 := congrArg Subtype.val (PartialJoin.calibration G).map_bot
    change G.coordinate (0 : unitInterval) = 0 at he0
    rw [he0] at ha
    exact (lt_irrefl 0) ha
  let P : ProductReadout J E B.contexts :=
    { read := fun c a => e (B.read c a)
      top := fun c => (congrArg e (B.top c)).trans e.map_top
      union := by
        intro c a b hab
        obtain ⟨hdom,hjoin⟩ := B.union c a b hab
        exact ⟨(mapJoin_domain_mk e B.join _ _).mpr hdom,
          (mapJoin_join_mk e B.join _ _).trans (congrArg e hjoin)⟩
      after := fun c a h => ⟨c.val ⊓ a, B.next c a (hn c a h)⟩
      meet := by
        intro c a b h
        exact (congrArg e (B.meet c a b (hn c a h))).trans (he _ _)
      mono := fun c => e.monotone.comp (B.mono c) }
  let h := e.trans (PartialJoin.calibration G)
  have hdef (x : unitInterval) : (h x).val = G.coordinate (e x) := rfl
  refine ⟨h,h.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · intro c a b ha
    have hpos : 0 < P.prob c a := by
      change (⊥ : unitInterval) < h (B.read c a)
      rw [← h.map_bot]
      exact h.strictMono (bot_lt_iff_ne_bot.mpr ha)
    exact P.prob_product hd c a b hpos
  · exact P.prob_union
  · exact P.prob_complement
  · intro c a b ha
    apply P.null_joint c a b
    change (h (B.read c a)).val = 0
    rw [ha,h.map_bot]
    rfl
  · intro k hk hone hadd x
    obtain ⟨_,_,_,_,only⟩ := J.additive_representation hd
    have he1 : (k ∘ e.symm) 1 = 1 := by
      change k (e.symm ⊤) = 1
      rw [e.symm.map_top,hone]
    have hs (x y : unitInterval) (hm : (x,y) ∈ J.domain) :
        (k ∘ e.symm) (J.join x y) = (k ∘ e.symm) x + (k ∘ e.symm) y := by
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      change k (e.symm ((mapJoin e B.join).join (e x) (e y))) =
        k (e.symm (e x)) + k (e.symm (e y))
      rw [mapJoin_join_mk,e.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply]
      exact hadd x y ((mapJoin_domain_mk e B.join x y).mp hm)
    have huniq := congrFun (only (k ∘ e.symm) (hk.comp e.symm.continuous) he1 hs) (e x)
    exact (congrArg k (e.symm_apply_apply x)).symm.trans (huniq.trans (hdef x).symm)

end Operational

#print axioms realised_operation_iff
#print axioms marginally_dense_pairs_do_not_determine_continuous_law
#print axioms mapJoin_distributive
#print axioms Readout.distributivity_at_realised
#print axioms Readout.distributivity_of_joint_realisation
#print axioms Operational.conditional_probability

end Foundation.BooleanCascade
