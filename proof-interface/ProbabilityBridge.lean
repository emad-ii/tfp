import Foundation.BooleanCascade
import Foundation.QuantitativeCascade
import Foundation.OperationalLifting
import Mathlib.Data.Finset.BooleanAlgebra

/-! # From a calibrated ambient operational algebra to a finite partition

The ambient operational hypotheses are where the rich calibration lives.
The finite readout inherits it by preimage, keeping the same contexts.
Nothing here assumes a continuum calibration can be realized on a finite
event and context table.
-/

open scoped unitInterval
open Foundation.Probability Foundation.ProbabilityExtensions Foundation.BooleanCascade

noncomputable section

namespace IntelligentEpistemology

/-- The product-scale readout constructed inside the Boolean cascade is
available on any Boolean-preserving finite restriction of the same arena. -/
theorem restrictOperationalReadout
    {E : Type*} [BooleanAlgebra E]
    {A : Type*} [Fintype A] [DecidableEq A]
    (B : Operational E)
    (event : Finset A → E)
    (topEvent : event ⊤ = ⊤)
    (preservesDisjoint : ∀ a b, Disjoint a b → Disjoint (event a) (event b))
    (preservesUnion : ∀ a b, event (a ⊔ b) = event a ⊔ event b)
    (preservesMeet : ∀ a b, event (a ⊓ b) = event a ⊓ event b)
    (monotoneEvent : Monotone event) :
    ∃ e : unitInterval ≃o unitInterval,
      ∃ P : ProductReadout (mapJoin e B.join) (Finset A) B.contexts,
        (mapJoin e B.join).Distributive ∧
        ∀ c a, P.read c a = e (B.read c (event a)) := by
  obtain ⟨e, _, e0, _, he⟩ := B.conj.multiplicative_representation
  let G := mapGrid e B.grid
  let J := mapJoin e B.join
  have distributes : J.Distributive :=
    mapJoin_distributive B.join B.conj.op e he B.distribute
  have priorNonzero (c : B.contexts) (a : Finset A)
      (positive : 0 < G.coordinate (e (B.read c (event a)))) :
      B.read c (event a) ≠ ⊥ := by
    intro zero
    rw [zero, e0] at positive
    have zeroCoordinate := congrArg Subtype.val (PartialJoin.calibration G).map_bot
    change G.coordinate (0 : unitInterval) = 0 at zeroCoordinate
    rw [zeroCoordinate] at positive
    exact (lt_irrefl 0) positive
  let P : ProductReadout J (Finset A) B.contexts :=
    { read := fun c a => e (B.read c (event a))
      top := fun c => by
        rw [topEvent]
        exact (congrArg e (B.top c)).trans e.map_top
      union := by
        intro c a b separate
        obtain ⟨inDomain, joined⟩ := B.union c (event a) (event b)
          (preservesDisjoint a b separate)
        rw [preservesUnion]
        exact ⟨(mapJoin_domain_mk e B.join _ _).mpr inDomain,
          (mapJoin_join_mk e B.join _ _).trans (congrArg e joined)⟩
      after := fun c a positive =>
        ⟨c.val ⊓ event a, B.next c (event a) (priorNonzero c a positive)⟩
      meet := by
        intro c a b positive
        rw [preservesMeet]
        exact (congrArg e (B.meet c (event a) (event b)
          (priorNonzero c a positive))).trans (he _ _)
      mono := fun c => e.monotone.comp ((B.mono c).comp monotoneEvent) }
  exact ⟨e, P, distributes, fun _ _ => rfl⟩

/-- The actual Boolean restriction along a partition map, not an assumed
finite product readout. Surjectivity of the partition map is unnecessary:
empty labels simply have probability zero. -/
theorem partitionReadout
    {World Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (B : Operational (Set World))
    (cell : World → Atom) :
    ∃ e : unitInterval ≃o unitInterval,
      ∃ P : ProductReadout (mapJoin e B.join) (Finset Atom) B.contexts,
        (mapJoin e B.join).Distributive ∧
        ∀ c a, P.read c a = e (B.read c (cell ⁻¹' (↑a : Set Atom))) := by
  apply restrictOperationalReadout B (fun a : Finset Atom => cell ⁻¹' (↑a : Set Atom))
  · ext x
    simp
  · intro a b separate
    rw [Set.disjoint_left]
    intro x xa xb
    exact Finset.disjoint_left.mp separate xa xb
  · intro a b
    ext x
    simp
  · intro a b
    ext x
    simp
  · exact fun _ _ h _ hx => h hx

section Uniqueness

/-- The product coordinate used to construct a witness may be presented in
different ways. After normalizing addition on the original joins, every
eligible scalar has the same values on the original readout. -/
theorem normalizedCoordinate
    {G : RefinementGrid unitInterval}
    (J : PartialJoin G)
    (e : unitInterval ≃o unitInterval)
    (distributes : (mapJoin e J).Distributive) :
    ∃! coordinate : unitInterval → ℝ,
      Continuous coordinate ∧ coordinate ⊤ = 1 ∧
        ∀ x y, (x, y) ∈ J.domain →
          coordinate (J.join x y) = coordinate x + coordinate y := by
  let imageGrid := mapGrid e G
  let imageJoin := mapJoin e J
  let normal := e.trans (PartialJoin.calibration imageGrid)
  have normalDef (x : unitInterval) : (normal x).val = imageGrid.coordinate (e x) := rfl
  refine ⟨fun x => (normal x).val, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact continuous_subtype_val.comp normal.continuous
  · exact congrArg Subtype.val normal.map_top
  · intro x y legal
    simp only [normalDef]
    rw [← mapJoin_join_mk e J]
    exact imageJoin.joins_add ((mapJoin_domain_mk e J x y).mpr legal)
  · rintro alternative ⟨continuous, atTop, add⟩
    obtain ⟨_, _, _, _, only⟩ := imageJoin.additive_representation distributes
    have normalized : (alternative ∘ e.symm) 1 = 1 := by
      change alternative (e.symm ⊤) = 1
      rw [e.symm.map_top, atTop]
    have disjointAdd (x y : unitInterval) (legal : (x, y) ∈ imageJoin.domain) :
        (alternative ∘ e.symm) (imageJoin.join x y) =
          (alternative ∘ e.symm) x + (alternative ∘ e.symm) y := by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      change alternative (e.symm ((mapJoin e J).join (e x) (e y))) =
        alternative (e.symm (e x)) + alternative (e.symm (e y))
      rw [mapJoin_join_mk, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
      exact add x y ((mapJoin_domain_mk e J x y).mp legal)
    funext x
    have equality := congrFun (only (alternative ∘ e.symm)
      (continuous.comp e.symm.continuous) normalized disjointAdd) (e x)
    exact (congrArg alternative (e.symm_apply_apply x)).symm.trans
      (equality.trans (normalDef x).symm)

open Foundation.Information

/-- For a given accounting operation the common KL coefficient is unique.
A single nontrivial binary comparison is enough to read out its unit. -/
theorem fixedAccountingUnit (accounting : Accounting) :
    ∃! factor : ℝ, 0 < factor ∧
      ∀ {Atom : Type} [Fintype Atom] {q p : Atom → ℝ},
        IsLaw q → IsLaw p → Dominated q p → accounting.cost q p = factor * kl q p := by
  obtain ⟨factor, positive, formula⟩ := accounting_determines_kl accounting
  refine ⟨factor, ⟨positive, formula⟩, ?_⟩
  rintro alternative ⟨_, hull⟩
  let q := point true
  let p := binary (1 / 2)
  have qLaw : IsLaw q := point_law true
  have pLaw : IsLaw p := binary_law (by constructor <;> norm_num)
  have supported : Dominated q p := by
    intro i _
    cases i <;> norm_num [p, binary]
  have distinct : q ≠ p := by
    intro h
    have h' := congrFun h true
    norm_num [q, p, point, binary] at h'
  have klNonzero : kl q p ≠ 0 :=
    fun zero => distinct ((kl_eq_zero_iff qLaw pLaw supported).mp zero)
  exact mul_right_cancel₀ klNonzero
    ((hull qLaw pLaw supported).symm.trans (formula qLaw pLaw supported))

end Uniqueness

section QuantitativeEndpoint

open scoped BigOperators
open Foundation.Information Foundation.QuantitativeCascade

/-- Calibrate once in the ambient algebra. Then derive the finite law,
relative entropy, counting completion and actual revision on the same
context. The exact finite accounting rule is a separate, explicit input. -/
theorem ambientPartitionCascade
    {World Atom Reference : Type}
    [Fintype Atom] [DecidableEq Atom] [Nonempty Atom]
    (raw : Foundation.OperationalLifting.Raw (Set World))
    (jointlyRealised : ∀ z x y, (x, y) ∈ raw.join.domain →
      (z, x, y) ∈ closure raw.nestedDisjoint)
    (cell : World → Atom)
    (current : raw.contexts)
    (accounting : Accounting)
    (allowed : Set Reference)
    (references : Reference → Atom → ℝ)
    (referenceLaws : ∀ r ∈ allowed, IsLaw (references r))
    (initial retained fresh : Set (Atom → ℝ))
    (initialLaws : ∀ q ∈ initial, IsLaw q)
    (retainedLaws : ∀ q ∈ retained, IsLaw q) :
    ∃ scale : unitInterval ≃o unitInterval,
      ∃ readout : ProductReadout (mapJoin scale raw.join) (Finset Atom) raw.contexts,
        (∀ c a, readout.read c a = scale (raw.read c (cell ⁻¹' (↑a : Set Atom)))) ∧
        (∃! k : unitInterval → ℝ, Continuous k ∧ k ⊤ = 1 ∧
          ∀ x y, (x, y) ∈ raw.join.domain → k (raw.join.join x y) = k x + k y) ∧
        let prior := atoms readout current
        IsLaw prior ∧
          (∀ a, readout.prob current a = ∑ i ∈ a, prior i) ∧
          (∀ alternative : Atom → ℝ,
            (∀ a, readout.prob current a = ∑ i ∈ a, alternative i) →
              alternative = prior) ∧
          (∀ a b (h : 0 < readout.prob current a),
            readout.prob current (a ∩ b) =
              readout.prob current a * readout.prob (readout.after current a h) b) ∧
          ∃ factor : ℝ, 0 < factor ∧
            (∀ q p : Atom → ℝ,
              IsLaw q → IsLaw p → Dominated q p → accounting.cost q p = factor * kl q p) ∧
            finiteOpt (fun q => score accounting q (uniform Atom)) initial =
              {q | q ∈ initial ∧ ∀ r ∈ initial, entropy r ≤ entropy q} ∧
            finiteOpt (fun q => score accounting q prior) (retained ∩ fresh) =
              finiteOpt (fun q => updateCost q prior) (retained ∩ fresh) ∧
            answerPaths (score accounting) allowed references initial (retained ∩ fresh) =
              answerPaths updateCost allowed references initial (retained ∩ fresh) := by
  obtain ⟨scale, readout, distributes, retainedReading⟩ :=
    partitionReadout (raw.operational_from_disjoint jointlyRealised) cell
  obtain ⟨priorLaw, events, _, product, k, positive, formula, _, _,
      maxEntropy, revision, paths, _⟩ :=
    quantitative_cascade readout distributes accounting allowed references
      referenceLaws initial retained fresh initialLaws retainedLaws current
  exact ⟨scale, readout, retainedReading, normalizedCoordinate raw.join scale distributes,
    priorLaw, events,
    fun alternative readings => atoms_unique readout current alternative readings,
    product, k, positive, formula, maxEntropy, revision, paths⟩

end QuantitativeEndpoint

#print axioms restrictOperationalReadout
#print axioms partitionReadout
#print axioms ambientPartitionCascade
#print axioms normalizedCoordinate
#print axioms fixedAccountingUnit

end IntelligentEpistemology
