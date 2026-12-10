import Foundation.ProbabilityExtensions
import Foundation.ProjectionExtensions

/-! # The finite quantitative cascade (§8.1)
One atom space, one calibrated readout and one exact accounting rule. The
old and newly revised distributions live on the same probability simplex.
Every prior case and every attained solution is kept. Empty or infinite
cases are not disguised as solutions to an optimization problem. -/

open scoped BigOperators unitInterval
open Foundation.Information Foundation.Probability Foundation.ProbabilityExtensions

noncomputable section
namespace Foundation.QuantitativeCascade

section Readout

variable {Ω K : Type*} [Fintype Ω] [DecidableEq Ω]
  {G : RefinementGrid unitInterval} {J : PartialJoin G}
  (B : ProductReadout J (Finset Ω) K)

/-- The current probability law is literally the restriction of the
calibrated Boolean readout to the singleton events. -/
def atoms (c : K) : Ω → ℝ := fun i => B.prob c {i}

def valuation (c : K) : FiniteValuation Ω where
  value := B.prob c
  nonneg := fun a => (G.coordinate_mem (B.read c a)).1
  total := B.prob_top c
  disjoint_add := fun a b h => J.graph_iff.mp (B.union c a b h)

theorem atoms_law (c : K) : IsLaw (atoms B c) :=
  ⟨fun i => (valuation B c).nonneg {i},
    ((valuation B c).sum_atoms Finset.univ).symm.trans (valuation B c).total⟩

theorem event_from_atoms (c : K) (e : Finset Ω) : B.prob c e = ∑ i ∈ e, atoms B c i :=
  (valuation B c).sum_atoms e

theorem atoms_unique (c : K) (p : Ω → ℝ) (reads : ∀ e, B.prob c e = ∑ i ∈ e, p i) :
    p = atoms B c := by
  funext i
  simpa [atoms] using (reads {i}).symm

end Readout

section Scores
variable {Ω : Type} [Fintype Ω]

/-- Only the finite accounting rule is used on the face where it is
defined. Crossing the support face is the extended KL boundary,
not a call to the real logarithm at zero. -/
def score (D : Accounting) (q p : Ω → ℝ) : WithTop ℝ := by
  classical
  exact if Dominated q p then ↑(D.cost q p) else ⊤

/-- An actual completion has finite total cost and attains the minimum. -/
def finiteOpt (f : (Ω → ℝ) → WithTop ℝ) (C : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {q | q ∈ minimizers f C ∧ f q ≠ ⊤}

theorem finite_opt_kl (D : Accounting) {k : ℝ} (hk : 0 < k)
    (formula : ∀ q p : Ω → ℝ, IsLaw q → IsLaw p → Dominated q p → D.cost q p = k * kl q p)
    {p : Ω → ℝ} (hp : IsLaw p) (C : Set (Ω → ℝ)) (laws : ∀ q ∈ C, IsLaw q) :
    finiteOpt (fun q => score D q p) C = finiteOpt (fun q => updateCost q p) C := by
  classical
  have order (q r : Ω → ℝ) (hq : q ∈ C) (hr : r ∈ C) :
      score D q p ≤ score D r p ↔ updateCost q p ≤ updateCost r p := by
    by_cases dq : Dominated q p <;> by_cases dr : Dominated r p
    · simp only [score,updateCost,dq,dr,ite_true,formula q p (laws q hq) hp dq,
        formula r p (laws r hr) hp dr,WithTop.coe_le_coe]
      exact mul_le_mul_iff_right₀ hk
    · simp [score,updateCost,dq,dr]
    · simp [score,updateCost,dq,dr]
    · simp [score,updateCost,dq,dr]
  have support (q : Ω → ℝ) : score D q p ≠ ⊤ ↔ updateCost q p ≠ ⊤ := by
    by_cases dq : Dominated q p <;> simp [score,updateCost,dq]
  ext q
  change ((q ∈ C ∧ ∀ r ∈ C, score D q p ≤ score D r p) ∧ score D q p ≠ ⊤) ↔
    ((q ∈ C ∧ ∀ r ∈ C, updateCost q p ≤ updateCost r p) ∧ updateCost q p ≠ ⊤)
  constructor <;> rintro ⟨⟨hq,h⟩, hs⟩
  · exact ⟨⟨hq,fun r hr => (order q r hq hr).mp (h r hr)⟩,(support q).mp hs⟩
  · exact ⟨⟨hq,fun r hr => (order q r hq hr).mpr (h r hr)⟩,(support q).mpr hs⟩

theorem counting_opt [Nonempty Ω] (C : Set (Ω → ℝ)) (laws : ∀ q ∈ C, IsLaw q) :
    finiteOpt (fun q => updateCost q (uniform Ω)) C =
      {q | q ∈ C ∧ ∀ r ∈ C, entropy r ≤ entropy q} := by
  classical
  have dom (q : Ω → ℝ) : Dominated q (uniform Ω) :=
    fun _ _ => inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ext q
  change ((q ∈ C ∧ ∀ r ∈ C, updateCost q (uniform Ω) ≤ updateCost r (uniform Ω)) ∧
    updateCost q (uniform Ω) ≠ ⊤) ↔ q ∈ C ∧ ∀ r ∈ C, entropy r ≤ entropy q
  constructor
  · rintro ⟨⟨hq,ho⟩,_⟩
    exact ⟨hq,(counting_min_iff_max C laws hq).mp (fun r hr => by
      simpa only [updateCost_finite (dom _),WithTop.coe_le_coe] using ho r hr)⟩
  · rintro ⟨hq,ho⟩
    refine ⟨⟨hq,fun r hr => ?_⟩,by simp [updateCost_finite (dom q)]⟩
    simpa only [updateCost_finite (dom _),WithTop.coe_le_coe] using
      (counting_min_iff_max C laws hq).mpr ho r hr

/-- A finite attained answer is not interchangeable with an unbounded
or unsupported comparison. If finite cases exist their value has a
real infimum; attaining it is a separate, exact statement. -/
def CompletionShapes (p : Ω → ℝ) (C : Set (Ω → ℝ)) : Prop :=
    let F := C ∩ {q | Dominated q p}
    ((finiteOpt (fun q => updateCost q p) C = ∅ ↔
      ¬ ∃ q ∈ F, ∀ r ∈ F, kl q p ≤ kl r p)) ∧
    (F.Nonempty → ∃ b : ℝ, IsGLB ((fun q => kl q p) '' F) b ∧
      finiteOpt (fun q => updateCost q p) C = {q | q ∈ F ∧ kl q p = b})

/-- Full boundary classification, independent of the existence of a
closed-convex projection. The feasible set and its supported face are
both retained, so an empty problem, an all-infinite problem and a finite
unattained infimum remain distinct. -/
theorem retention_shapes {p : Ω → ℝ} (hp : IsLaw p)
    (C : Set (Ω → ℝ)) (laws : ∀ q ∈ C, IsLaw q) : CompletionShapes p C := by
  unfold CompletionShapes
  intro F
  by_cases hf : F.Nonempty
  · obtain ⟨b,hb,hm⟩ := ProjectionExtensions.finite_retention_certificate hp C laws hf
    have he : finiteOpt (fun q => updateCost q p) C = {q | q ∈ F ∧ kl q p = b} := by
      ext q
      change (q ∈ minimizers _ C ∧ updateCost q p ≠ ⊤) ↔ _
      rw [hm]
      constructor
      · rintro ⟨⟨hC,hd,he⟩,_⟩
        exact ⟨⟨hC,hd⟩,he⟩
      · rintro ⟨⟨hC,hd⟩,he⟩
        exact ⟨⟨hC,hd,he⟩,by simp [updateCost_finite hd]⟩
    refine ⟨?_,fun _ => ⟨b,hb,he⟩⟩
    rw [he, ← ProjectionExtensions.all_attainments _ F hb, ← Set.not_nonempty_iff_eq_empty]
    rfl
  · have emptyOpt : finiteOpt (fun q => updateCost q p) C = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨⟨hq,_⟩,fin⟩
      have hdom : Dominated q p := by
        by_contra bad
        exact fin (updateCost_infinite bad)
      exact hf ⟨q,hq,hdom⟩
    exact ⟨iff_of_true emptyOpt (by rintro ⟨q,hq,_⟩; exact hf ⟨q,hq⟩),
      fun h => False.elim (hf h)⟩

/-- All genuine two-stage outcomes. The second score uses the exact law
found in the first stage as its reference. Keeping labels prevents
accidentally dropping distinct reference cases that share an optimizer. -/
def answerPaths {R : Type*} (f : (Ω → ℝ) → (Ω → ℝ) → WithTop ℝ)
    (allowed : Set R) (references : R → Ω → ℝ)
    (initial target : Set (Ω → ℝ)) : Set (R × (Ω → ℝ) × (Ω → ℝ)) :=
  {r | r.1 ∈ allowed ∧ r.2.1 ∈ finiteOpt (fun q => f q (references r.1)) initial ∧
    r.2.2 ∈ finiteOpt (fun q => f q r.2.1) target}

/-- No intermediate prior is supplied: all allowed priors and revisions
are compared. The accounting scale cancels at both links. -/
theorem paths_kl {R : Type*} (D : Accounting) {k : ℝ} (hk : 0 < k)
    (formula : ∀ q p : Ω → ℝ, IsLaw q → IsLaw p → Dominated q p → D.cost q p = k * kl q p)
    (allowed : Set R) (refs : R → Ω → ℝ) (refLaw : ∀ r ∈ allowed, IsLaw (refs r))
    (initial target : Set (Ω → ℝ)) (h₁ : ∀ q ∈ initial, IsLaw q)
    (h₂ : ∀ q ∈ target, IsLaw q) :
    answerPaths (score D) allowed refs initial target =
    answerPaths updateCost allowed refs initial target := by
  ext ⟨r,p,q⟩
  change (r ∈ allowed ∧ p ∈ finiteOpt (fun q => score D q (refs r)) initial ∧
      q ∈ finiteOpt (fun q => score D q p) target) ↔
    (r ∈ allowed ∧ p ∈ finiteOpt (fun q => updateCost q (refs r)) initial ∧
      q ∈ finiteOpt (fun q => updateCost q p) target)
  constructor
  · rintro ⟨hr,hp,hq⟩
    refine ⟨hr,?_ ,?_⟩
    · exact finite_opt_kl D hk formula (refLaw r hr) initial h₁ ▸ hp
    · exact finite_opt_kl D hk formula (h₁ p hp.1.1) target h₂ ▸ hq
  · rintro ⟨hr,hp,hq⟩
    refine ⟨hr,?_ ,?_⟩
    · exact (finite_opt_kl D hk formula (refLaw r hr) initial h₁).symm ▸ hp
    · exact (finite_opt_kl D hk formula (h₁ p hp.1.1) target h₂).symm ▸ hq

end Scores

/-! ## Shared endpoint -/

/-- Probability, accounting, completion and revision on one finite atom space.

The Boolean readout supplies the prior used in revision. A single positive
accounting scale applies to all supported pairs and cancels in optimization.
Revision keeps the intersection of the retained and fresh constraints.
-/
theorem quantitative_cascade
    {Ω K R : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {G : RefinementGrid unitInterval} {J : PartialJoin G}
    (B : ProductReadout J (Finset Ω) K)
    (distributes : J.Distributive)
    (D : Accounting)
    (allowed : Set R)
    (refs : R → Ω → ℝ)
    (refLaw : ∀ r ∈ allowed, IsLaw (refs r))
    (initial retained fresh : Set (Ω → ℝ))
    (initialLaws : ∀ q ∈ initial, IsLaw q)
    (retainedLaws : ∀ q ∈ retained, IsLaw q)
    (current : K) :
    let p := atoms B current
    -- The current atom masses, coordinate and conditional-product rule.
    IsLaw p ∧
      (∀ e, B.prob current e = ∑ i ∈ e, p i) ∧
      (∀ k : unitInterval → ℝ,
        Continuous k → k 1 = 1 →
        (∀ x y : unitInterval, (x, y) ∈ J.domain → k (J.join x y) = k x + k y) →
        k = G.coordinate) ∧
      (∀ a b (h : 0 < B.prob current a),
        B.prob current (a ∩ b) = B.prob current a * B.prob (B.after current a h) b) ∧
      -- One common scale for relative entropy, plus conditional accounting.
      ∃ k : ℝ, 0 < k ∧
        (∀ q r : Ω → ℝ,
          IsLaw q → IsLaw r → Dominated q r → D.cost q r = k * kl q r) ∧
        (∀ {Y : Type} [Fintype Y] (q : Ω → ℝ) (r s : Ω → Y → ℝ),
          IsLaw q → (∀ i, IsLaw (r i)) → (∀ i, IsLaw (s i)) →
          Dominated q p → (∀ i, q i ≠ 0 → Dominated (r i) (s i)) →
          D.cost (joint q r) (joint p s) = D.cost q p + ∑ i, q i * D.cost (r i) (s i)) ∧
        -- The complete family of completions, including counting completion.
        {rq : R × (Ω → ℝ) |
          rq.1 ∈ allowed ∧ rq.2 ∈ finiteOpt (fun q => score D q (refs rq.1)) initial} =
        {rq : R × (Ω → ℝ) |
          rq.1 ∈ allowed ∧ rq.2 ∈ finiteOpt (fun q => updateCost q (refs rq.1)) initial} ∧
        finiteOpt (fun q => score D q (uniform Ω)) initial =
          {q | q ∈ initial ∧ ∀ r ∈ initial, entropy r ≤ entropy q} ∧
        -- The actual current law is reused when both constraints must hold.
        finiteOpt (fun q => score D q p) (retained ∩ fresh) =
          finiteOpt (fun q => updateCost q p) (retained ∩ fresh) ∧
        answerPaths (score D) allowed refs initial (retained ∩ fresh) =
          answerPaths updateCost allowed refs initial (retained ∩ fresh) ∧
        (∀ r ∈ allowed, CompletionShapes (refs r) initial) ∧
        CompletionShapes p (retained ∩ fresh) := by
  intro p
  obtain ⟨k,hk,formula⟩ := accounting_determines_kl D
  have scalar_unique := (J.additive_representation distributes).choose_spec.2.2.2
  have target_laws : ∀ q ∈ retained ∩ fresh, IsLaw q := fun q h => retainedLaws q h.1
  refine ⟨atoms_law B current,event_from_atoms B current,scalar_unique,
    B.prob_product distributes current,
    k,hk,fun q r => formula (q := q) (p := r),?_,?_,?_,?_,?_,?_,?_⟩
  · intro Y _ q r s qlaw rlaw slaw dom domRows
    exact D.chain q p r s qlaw (atoms_law B current) rlaw slaw dom domRows
  · ext ⟨r,q⟩
    constructor <;> rintro ⟨hr,hq⟩
    · exact ⟨hr,(finite_opt_kl D hk (fun q p => formula (q := q) (p := p))
        (refLaw r hr) initial initialLaws) ▸ hq⟩
    · exact ⟨hr,(finite_opt_kl D hk (fun q p => formula (q := q) (p := p))
        (refLaw r hr) initial initialLaws).symm ▸ hq⟩
  · exact (finite_opt_kl D hk (fun q p => formula (q := q) (p := p)) uniform_isLaw initial initialLaws).trans
      (counting_opt initial initialLaws)
  · exact finite_opt_kl D hk (fun q r => formula (q := q) (p := r)) (atoms_law B current) _
      target_laws
  · exact paths_kl D hk (fun q r => formula (q := q) (p := r)) allowed refs refLaw _ _ initialLaws target_laws
  · exact fun r hr => retention_shapes (refLaw r hr) initial initialLaws
  · exact retention_shapes (atoms_law B current) _ target_laws

#print axioms atoms_law
#print axioms event_from_atoms
#print axioms atoms_unique
#print axioms finite_opt_kl
#print axioms counting_opt
#print axioms retention_shapes
#print axioms paths_kl
#print axioms quantitative_cascade

end Foundation.QuantitativeCascade
