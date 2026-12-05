import Foundation.Method
import Foundation.Determination
import Foundation.ExactUnderdetermination
import Foundation.MURootAudit

/-!
# From specified grounds to a complete answer

One existential assertion, MU, concerns the existence of a valid inference from
consistent grounds. No extra consequence relation or model is inferred from it.
The arguments below say what it means to answer *a given question*. Each uses
only the local data that enter its statement.
-/
namespace Foundation.MethodExtensions
open Method

/-! ## §§3.1–3.3. Naturality, symmetries and complete answers -/
open CategoryTheory

/-- A point at each description commutes with all changes of description. -/
def NaturalPoint {C : Type*} [Category C] (F : C ⥤ Type*) :=
  {s : (x : C) → F.obj x // ∀ {x y : C} (f : x ⟶ y), F.map f (s x) = s y}

/-- §3.1. Descent and transport in a single statement. The compatibility
hypothesis is checked *on presentations*, including arrows between different
descriptions. It is stronger than constancy on the fibres of q. -/
theorem presentation_naturality_iff {C X : Type*} [Category C]
    (F : C ⥤ Type*) (q : X → C) (onto : Function.Surjective q)
    (r : (x : X) → F.obj (q x)) :
    (∀ x y (g : q x ⟶ q y), F.map g (r x) = r y) ↔
      ∃! s : NaturalPoint F, ∀ x, s.val (q x) = r x := by
  constructor
  · intro h
    have htrans {a b : C} (h : a = b) (z : F.obj a) :
        HEq z (F.map (eqToHom h) z) := by
      subst b
      simp
    have hfib (x y : X) (e : q x = q y) : HEq (r x) (r y) :=
      (h x y (eqToHom e)) ▸ htrans e (r x)
    obtain ⟨s, hs, only⟩ := (Method.invariant_iff_unique_descent q onto r).mp hfib
    refine ⟨⟨s, ?_⟩, hs, fun t ht => Subtype.ext (only t.val ht)⟩
    intro a b g
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    simpa only [hs] using h x y g
  · rintro ⟨s, hs, _⟩ x y g
    simpa only [← hs x, ← hs y] using s.property g

/-- §3.2. The full answer can retain arrows and stabilizers, not merely a
set of isomorphism classes. Multiple representatives can be used for the
same answer. Taking their inherited arrows gives an equivalent groupoid
exactly when every supported object is represented up to isomorphism. -/
theorem full_groupoid_report_iff {D R : Type*} [Groupoid D] (report : R → D) :
    (inducedFunctor report).IsEquivalence ↔ ∀ d, ∃ r, Nonempty (report r ≅ d) := by
  constructor
  · intro h d
    exact ⟨(inducedFunctor report).objPreimage d, ⟨(inducedFunctor report).objObjPreimageIso d⟩⟩
  · intro h
    have : (inducedFunctor report).EssSurj := ⟨h⟩
    exact {}

/-- A point survives the symmetries of one description. -/
def FixedPointAt {C : Type*} [Category C] (F : C ⥤ Type*) (b : C) :=
  {a : F.obj b // ∀ f : b ⟶ b, F.map f a = a}

/-- On one connected family of equivalent descriptions, equivariant choices
are in bijection with points fixed by every symmetry at one description.
This neither picks a base point nor collapses all the admissible answers.
The noncomputable choice of paths disappears by symmetry invariance. -/
noncomputable def naturalPointsEquivFixed {C : Type*} [Groupoid C]
    (F : C ⥤ Type*) (b : C) (connected : ∀ x, Nonempty (b ⟶ x)) :
    NaturalPoint F ≃ FixedPointAt F b := by
  let p (x : C) : b ⟶ x := (connected x).some
  have independent (a : FixedPointAt F b) {x : C} (f g : b ⟶ x) :
      F.map f a.val = F.map g a.val := by
    have h := congrArg (F.map g) (a.property (f ≫ inv g))
    simpa only [← F.map_comp_apply, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id] using h
  refine ⟨fun s => ⟨s.val b, fun f => s.property f⟩,
    fun a => ⟨fun x => F.map (p x) a.val, ?_⟩, ?_, ?_⟩
  · intro x y f
    rw [← F.map_comp_apply]
    exact independent a _ _
  · intro s
    exact Subtype.ext (funext fun x => s.property (p x))
  · intro a
    exact Subtype.ext (a.property (p b))

/-- If one symmetry moves a proposed answer, it excludes that point from
any natural choice. No assertion is made about any third point. -/
theorem moved_point_excluded {C : Type*} [Category C] (F : C ⥤ Type*)
    {b : C} {a : F.obj b} (g : b ⟶ b) (moved : F.map g a ≠ a) :
    ∀ s : NaturalPoint F, s.val b ≠ a := by
  intro s h
  exact moved (h ▸ s.property g)

/-- §3.4. Presentations of a complete report may be chosen separately.
Soundness and exhaustion alone then force the same report at equal grounds
and transport of that report across every redescription. Neither truth nor
completeness is inferred merely from invariance under relabelling. -/
theorem complete_reports_from_presentations {X : Type*} (q : X → Problem)
    (R : (x : X) → Set (Quotient (q x).same))
    (complete : ∀ x, (q x).Sound (R x) ∧ (q x).Exhaustive (R x)) :
    (∀ x, R x = (q x).fullAnswer) ∧
    (∀ x y (e : Problem.Redescription (q x) (q y)), e.classes '' R x = R y) := by
  have heq (x) := ((q x).complete_iff _).mp (complete x)
  exact ⟨heq, fun x y e => by simpa only [heq] using e.transport_fullAnswer⟩

/-- §3.5. Extensional non-smuggling for three types of reading. Quotienting
presentations by the stated grounds retains *exactly* those supported
propositions, choices and operations whose full outputs descend. Equality
of operations here means equality on every argument, not agreement on a
sample. This does not certify the truth of the supplied grounds. -/
theorem three_readings_descend_iff {X G C V I O : Type*} (q : X → G)
    (onto : Function.Surjective q) (support : X → Set C) (choose : X → Option V)
    (operation : X → I → O) :
    (∀ x y, q x = q y →
      (∀ c, c ∈ support x ↔ c ∈ support y) ∧ choose x = choose y ∧
      ∀ i, operation x i = operation y i) ↔
    ∃! t : G → Set C × Option V × (I → O),
      ∀ x, t (q x) = (support x, choose x, operation x) := by
  let r (x : X) := (support x, choose x, operation x)
  have descent := Method.invariant_iff_unique_descent (A := fun _ => Set C × Option V × (I → O))
    q onto r
  constructor
  · intro h
    apply descent.mp
    intro x y he
    rcases h x y he with ⟨hC,hV,hO⟩
    exact heq_of_eq (Prod.ext (Set.ext hC) (Prod.ext hV (funext hO)))
  · intro h x y he
    have eq := eq_of_heq (descent.mpr h x y he)
    have hs : support x = support y := congrArg Prod.fst eq
    exact ⟨fun c => hs ▸ Iff.rfl, congrArg (fun z => z.2.1) eq,
      fun i => congrArg (fun z => z.2.2 i) eq⟩

/-! ## §§4–5. An episode, its witness, and the existential claim -/

/-- A proposed episode may lack either part of its content. Rule and
operator are tested against the *same* recorded premises and conclusion. -/
structure Episode {G L : Type*} (Operator : Type*) where
  grounds : Option G
  conclusion : Option L
  licenses : G → L → Prop
  performs : Operator → G → L → Prop

/-- §4.1. Separate witnesses for a licence and for an execution describe one
actual episode precisely because both refer to the same recorded content.
No operator is required to describe the abstract consequence relation. -/
theorem episode_iff {G L O : Type*} (E : Episode (G := G) (L := L) O) :
    (∃ g l o, E.grounds = some g ∧ E.conclusion = some l ∧
      E.licenses g l ∧ E.performs o g l) ↔
    ((∃ g l, E.grounds = some g ∧ E.conclusion = some l ∧ E.licenses g l) ∧
     (E.grounds.isSome ∧ E.conclusion.isSome) ∧
     ∃ g l o, E.grounds = some g ∧ E.conclusion = some l ∧ E.performs o g l) := by
  constructor
  · rintro ⟨g,l,o,hg,hl,ok,run⟩
    exact ⟨⟨g,l,hg,hl,ok⟩, by simp [hg,hl], ⟨g,l,o,hg,hl,run⟩⟩
  · rintro ⟨⟨g,l,hg,hl,ok⟩, _, ⟨g',l',o,hg',hl',run⟩⟩
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    exact ⟨g,l,o,hg,hl,ok,run⟩

/-- §§5.1, 19.1. A direct *finite* certificate of MU: one represented
premise and its identity inference. The proof term has no MU premise.
This is about a consequence structure, and selects no consequence relation. -/
structure IdentityCertificate {L Ctx : Type*} (S : Root.Consequence L Ctx) where
  premise : L
  consistent : S.consistent (S.singleton premise)
  reflexiveAt : S.valid (S.singleton premise) premise

theorem IdentityCertificate.mu {L Ctx : Type*} {S : Root.Consequence L Ctx}
    (d : IdentityCertificate S) : S.MU :=
  ⟨(S.singleton d.premise, d.premise), d.consistent, d.reflexiveAt⟩

/-- Self-application is *subsequent*. Once any particular judgment,
including an assessment of MU, is represented as a valid consequence from
consistent grounds, that judgment is itself an instance witnessing MU. -/
theorem judgement_witnesses_mu {L Ctx : Type*} (S : Root.Consequence L Ctx)
    {g : Ctx} {c : L} (hg : S.consistent g) (hc : S.valid g c) : S.MU :=
  ⟨(g,c),hg,hc⟩

/-! ## §6.1. An empty class is a complete classification -/

theorem impossibility_iff_empty_complete (P : Problem) :
    (∀ h, ¬ P.Feasible h) ↔ P.Sound ∅ ∧ P.Exhaustive ∅ := by
  rw [P.complete_iff, eq_comm, P.empty_iff]

/-! ## §19. The uses of a rule and the choice of a specification -/

/-- §19.2. In the proof tree of *any* rule system, a conclusion not already
among the enlarged premises must be the conclusion of a rule application.
It does not matter how many licensing propositions were added. -/
theorem derivable_outside_premises {L : Type*} (R : RuleBook L)
    {G : Set L} {b : L} (hb : b ∉ G) :
    R.Derivable G b ↔
      ∃ r, R.conclusion r = b ∧ ∀ i, R.Derivable G (R.premise r i) := by
  constructor
  · intro h
    cases h with
    | ground h => exact (hb h).elim
    | step r premises => exact ⟨r, rfl, premises⟩
  · rintro ⟨r, rfl, premises⟩
    exact .step r premises

/-- The literal conclusion must be different from the extra licensing
premises. To see why finite iterations of Carroll's demand do not help,
keep the formulas rather than treating them as equally named atoms. -/
inductive CarrollFormula where
  | premise | goal
  | and : CarrollFormula → CarrollFormula → CarrollFormula
  | imp : CarrollFormula → CarrollFormula → CarrollFormula
  deriving DecidableEq

namespace CarrollFormula
/-- Stage zero licenses A,A→B. Each later stage adds the previous licence
to the conjunction on the left, never changing the target. -/
def requirements : ℕ → CarrollFormula
  | 0 => and premise (imp premise goal)
  | n+1 => and (requirements n) (imp (requirements n) goal)

def grounds (n : ℕ) : Set CarrollFormula :=
  {c | c = premise ∨ c = imp premise goal ∨ ∃ i < n, c = imp (requirements i) goal}

/-- No finite (or arbitrarily extended prefix of) iterations of the
printed licensing proposition turns the goal itself into a premise. -/
theorem goal_requires_rule (R : RuleBook CarrollFormula) (n : ℕ) :
    R.Derivable (grounds n) goal ↔
    ∃ r, R.conclusion r = goal ∧ ∀ i, R.Derivable (grounds n) (R.premise r i) := by
  apply derivable_outside_premises
  simp [grounds]
end CarrollFormula

/-- §19.4. Submit the tag and the candidate together. Equivalence between
different specifications is precisely the supplied relation on tagged reports. -/
def higherProblem {D : Type*} (P : D → Problem)
    (e : Setoid ((d : D) × Quotient (P d).same)) : Problem where
  Language := (d : D) × (P d).Candidate
  Candidate := (d : D) × (P d).Candidate
  Output := (d : D) × Quotient (P d).same
  constraints := {x | (P x.1).Feasible x.2}
  consequence := fun S x => x ∈ S
  question := id
  report := fun x => ⟨x.1, (P x.1).answerClass x.2⟩
  same := e

theorem higher_answer {D : Type*} (P : D → Problem)
    (e : Setoid ((d : D) × Quotient (P d).same)) :
    (higherProblem P e).fullAnswer =
      {z | ∃ d, ∃ a ∈ (P d).fullAnswer, Quotient.mk e ⟨d,a⟩ = z} := by
  ext z
  constructor
  · rintro ⟨⟨d,h⟩, hh, rfl⟩
    exact ⟨d, _, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨d, _, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨⟨d,h⟩, hh, rfl⟩

/-- If the given case relation leaves two supported tagged outcomes
inequivalent, selecting one of them fails to be a complete answer. -/
theorem higher_answer_not_singleton {D : Type*} (P : D → Problem)
    (e : Setoid ((d : D) × Quotient (P d).same)) {d d' : D}
    {a : Quotient (P d).same} {a' : Quotient (P d').same}
    (ha : a ∈ (P d).fullAnswer) (ha' : a' ∈ (P d').fullAnswer)
    (distinct : ¬ e.r ⟨d,a⟩ ⟨d',a'⟩) :
    ¬ ∃ z, (higherProblem P e).fullAnswer = {z} := by
  change ¬ ∃ z : Quotient e, (higherProblem P e).fullAnswer = ({z} : Set (Quotient e))
  rintro ⟨z,h⟩
  rw [higher_answer] at h
  have mem (j : D) (b : Quotient (P j).same) (hb : b ∈ (P j).fullAnswer) :
      Quotient.mk e ⟨j,b⟩ = z := by
    exact h.le (show ∃ d, ∃ v ∈ (P d).fullAnswer, Quotient.mk e ⟨d,v⟩ = Quotient.mk e ⟨j,b⟩ from ⟨j,b,hb,rfl⟩)
  exact distinct (Quotient.exact ((mem d a ha).trans (mem d' a' ha').symm))

/-- §19.5. The very same observed bit can have *every* strictly positive
likelihood ratio in a binary channel. The complementary bit receives the
remaining row probability. No limit or change of signal is involved. -/
theorem signal_realizes_every_ratio {r : ℝ} (hr : 0 < r) :
    ∃ a b : ℝ, a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ a / b = r := by
  have h : 0 < 1 + r := by linarith
  refine ⟨r / (1+r), 1 / (1+r), ⟨div_pos hr h, ?_⟩,
    ⟨div_pos zero_lt_one h, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith
  · field_simp

/-- For a nondegenerate prior this same ratio gives exactly the sign of
the change in posterior belief. Null evidence is outside this statement. -/
theorem posterior_shift {p a b : ℝ} (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (hb : 0 < b) :
    let post := p*a/(p*a+(1-p)*b)
    (p < post ↔ 1 < a/b) ∧ (post = p ↔ a/b = 1) ∧ (post < p ↔ a/b < 1) := by
  have hz : 0 < p*a+(1-p)*b := add_pos (mul_pos hp ha) (mul_pos (sub_pos.mpr hp') hb)
  have fac : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  dsimp only
  have hx : p*a/(p*a+(1-p)*b) - p = (p*(1-p) / (p*a+(1-p)*b))*(a-b) := by
    field_simp
    ring
  have pos := div_pos fac hz
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, hx, mul_pos_iff_of_pos_left pos, sub_pos, lt_div_iff₀ hb, one_mul]
  · rw [← sub_eq_zero, hx, mul_eq_zero, or_iff_right (ne_of_gt pos), sub_eq_zero,
      div_eq_iff hb.ne', one_mul]
  · rw [← sub_neg, hx, div_lt_iff₀ hb, one_mul]
    simpa only [mul_zero, sub_neg] using (mul_lt_mul_iff_right₀ pos (b := a-b) (c := 0))

/-! ## §25. What the empirical quotient preserves -/

open MeasureTheory Filter

/-- The map whose kernel is empirical equivalence records the *whole* law
for every policy. Policies may be history-dependent; they need not be fixed
action sequences. -/
def empiricalProfile {M A H : Type*} [MeasurableSpace H]
    (law : M → A → Measure H) (m : M) : A → Measure H := law m

theorem empirical_quotient_descent {M A H V : Type*} [MeasurableSpace H]
    (law : M → A → Measure H) (value : M → V) :
    (∀ m n, (∀ a, law m a = law n a) → value m = value n) ↔
      ∃! f : Quot (fun m n => empiricalProfile law m = empiricalProfile law n) → V,
        ∀ m, f (Quot.mk _ m) = value m := by
  constructor
  · intro h
    exact ⟨Quot.lift value (fun m n eq => h m n (congrFun eq)), fun _ => rfl,
      fun f hf => funext fun q => Quot.inductionOn q hf⟩
  · rintro ⟨f, hf, _⟩ m n same
    exact (hf m).symm.trans ((congrArg f (Quot.sound (funext same))).trans (hf n))

/-- §25.1. All positive shared events, not just atoms or predetermined
histories. Normalized model weights are meaningful at non-null evidence. -/
theorem empirical_odds {M A H : Type*} [MeasurableSpace H] (law : M → A → Measure H)
    {m n : M} (same : ∀ a, law m a = law n a) (a : A) (event : Set H)
    (p : M → ℝ) (z : ℝ) (hn : 0 < p n) (hz : 0 < z)
    (he : 0 < (law n a).real event) :
    (p m * (law m a).real event / z) / (p n * (law n a).real event / z) = p m / p n := by
  rw [same a]
  field_simp

/-- §25.2 (necessity). Equal full-history laws cannot yield two different
almost-sure limits for a fixed family of decision rules. -/
theorem learnable_invariant {M A H V : Type*} [MeasurableSpace H] [TopologicalSpace V]
    [T2Space V] (law : M → A → Measure H) [∀ m a, IsProbabilityMeasure (law m a)]
    {m n : M} (a : A) (same : law m a = law n a)
    (rule : ℕ → H → V) (value : M → V)
    (correct : ∀ x, ∀ᵐ h ∂law x a, Tendsto (fun i => rule i h) atTop (nhds (value x))) :
    value m = value n := by
  have hm := correct m
  rw [same] at hm
  exact (hm.and (correct n)).exists.elim fun _ h => tendsto_nhds_unique h.1 h.2

/-- §25.2: One bit as the *entire* observable history. Distinct full-history
laws separate the two models in the quotient. They still share a positive atom;
on that history no single sequence of answers can learn both labels. -/
theorem quotient_does_not_imply_learnable :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      ¬ ∃ r : ℕ → Bool → ℝ,
        (∀ᵐ h ∂μ, Tendsto (fun n => r n h) atTop (nhds 0)) ∧
        (∀ᵐ h ∂ν, Tendsto (fun n => r n h) atTop (nhds 1)) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1/3, by norm_num⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨2/3, by norm_num⟩
  let μ := ProbabilityTheory.bernoulliMeasure true false p
  let ν := ProbabilityTheory.bernoulliMeasure true false q
  have hp : μ.real {true} = 1/3 := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    p (measurableSet_singleton _) (by simp) (by simp)
  have hq : ν.real {true} = 2/3 := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    q (measurableSet_singleton _) (by simp) (by simp)
  refine ⟨μ, ν, inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure ..)),
    inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure ..)), ?_, ?_⟩
  · intro h
    rw [h, hq] at hp
    norm_num at hp
  · rintro ⟨r, hμ, hν⟩
    have posμ : μ {true} ≠ 0 := fun h => by simp [measureReal_def, h] at hp
    have posν : ν {true} ≠ 0 := fun h => by norm_num [measureReal_def, h] at hq
    have hu := ae_iff_of_countable.mp hμ true posμ
    have hv := ae_iff_of_countable.mp hν true posν
    exact zero_ne_one (tendsto_nhds_unique hu hv)

/-- §25.3. Finite sequences of ordinary non-null Bayesian updates preserve
a zero coordinate. The identity also holds algebraically at a zero denominator;
that value is not a posterior and is not needed for the claim. -/
theorem iterated_update_preserves_zero {M : Type*} (p : ℕ → M → ℝ)
    (like : ℕ → M → ℝ) (z : ℕ → ℝ)
    (update : ∀ i m, p (i+1) m = p i m * like i m / z i)
    {m : M} (absent : p 0 m = 0) : ∀ i, p i m = 0 := by
  intro i
  induction i with
  | zero => exact absent
  | succ i ih => simp [update i m, ih]

#print axioms complete_reports_from_presentations
#print axioms three_readings_descend_iff
#print axioms CarrollFormula.goal_requires_rule
#print axioms higher_answer_not_singleton
#print axioms posterior_shift
#print axioms presentation_naturality_iff
#print axioms full_groupoid_report_iff
#print axioms episode_iff
#print axioms IdentityCertificate.mu
#print axioms judgement_witnesses_mu
#print axioms naturalPointsEquivFixed
#print axioms moved_point_excluded
#print axioms impossibility_iff_empty_complete
#print axioms derivable_outside_premises
#print axioms higher_answer
#print axioms signal_realizes_every_ratio
#print axioms empirical_quotient_descent
#print axioms empirical_odds
#print axioms learnable_invariant
#print axioms quotient_does_not_imply_learnable
#print axioms iterated_update_preserves_zero

end Foundation.MethodExtensions
