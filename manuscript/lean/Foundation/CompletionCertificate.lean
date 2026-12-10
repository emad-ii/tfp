import Foundation.MaxEnt
import Mathlib

/-!
# The complete reference-indexed report

A permitted reference does not choose its own minimum. For each reference
we keep every attaining state and record the distinction between an empty
constraint set, no finite candidate, and a nonattained infimum.
-/
namespace Foundation.CompletionCertificate
open Set

/-- Here `none` marks a score outside the optimisation domain, not a
value that can tie as a minimiser. (L) can itself be an extended order. -/
structure Problem (R X L : Type*) where
  permitted : Set R
  feasible : Set X
  cost : R → X → Option L

/-- The two logically distinct boundaries are not collapsed into an empty
minimum set. Each unattained case carries its strict lower cut. -/
structure Report (R X L : Type*) where
  minima : Set (R × X × L)
  infeasible : Set R
  nonfinite : Set R
  unattained : Set (R × Set L)

namespace Problem

variable {R X L : Type*} (P : Problem R X L)

def scored (r : R) : Set (X × L) :=
  {a | a.1 ∈ P.feasible ∧ P.cost r a.1 = some a.2}

def values (r : R) : Set L :=
  Prod.snd '' P.scored r

variable [LinearOrder L]

def minimizing (r : R) : Set (X × L) :=
  {a | a ∈ P.scored r ∧ a.2 ∈ lowerBounds (P.values r)}

def strictCut (r : R) : Set L :=
  {l | ∀ m ∈ P.values r, l < m}

def report : Report R X L where
  minima := {a | a.1 ∈ P.permitted ∧ a.2 ∈ P.minimizing a.1}
  infeasible := {r | r ∈ P.permitted ∧ P.feasible = ∅}
  nonfinite := {r | r ∈ P.permitted ∧ P.feasible.Nonempty ∧ P.scored r = ∅}
  unattained := {a | a.1 ∈ P.permitted ∧ (P.scored a.1).Nonempty ∧
    P.minimizing a.1 = ∅ ∧ a.2 = P.strictCut a.1}

theorem point_iff {r : R} {x : X} {v : L} :
    (r,x,v) ∈ P.report.minima ↔ r ∈ P.permitted ∧ x ∈ P.feasible ∧
      P.cost r x = some v ∧ ∀ y ∈ P.feasible, ∀ w,
        P.cost r y = some w → v ≤ w := by
  constructor
  · rintro ⟨hr,⟨hC,hv⟩,hm⟩
    exact ⟨hr,hC,hv,fun y hy w hw => hm ⟨(y,w),⟨hy,hw⟩,rfl⟩⟩
  · rintro ⟨hr,hC,hv,hm⟩
    refine ⟨hr,⟨hC,hv⟩,?_⟩
    rintro _ ⟨⟨y,w⟩,⟨hy,hw⟩,rfl⟩
    exact hm y hy w hw

theorem nonfinite_iff {r : R} :
    r ∈ P.report.nonfinite ↔ r ∈ P.permitted ∧ P.feasible.Nonempty ∧
      ∀ x ∈ P.feasible, P.cost r x = none := by
  classical
  change (r ∈ P.permitted ∧ P.feasible.Nonempty ∧ P.scored r = ∅) ↔ _
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    cases he : P.cost r x with
    | none => rfl
    | some v => exact (h (x,v) ⟨hx,he⟩).elim
  · rintro h ⟨x,v⟩ ⟨hx,hv⟩
    rw [h x hx] at hv
    simp at hv

/-- An unattained nonempty branch has a strict improvement at every
admissible score. This is a genuine certificate even when no infimum value
exists in the cost type. -/
theorem no_minimum_iff {r : R} :
    P.minimizing r = ∅ ↔
      ∀ v ∈ P.values r, ∃ w ∈ P.values r, w < v := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    by_contra! hn
    exact h x ⟨hx,hn⟩
  · rintro h x ⟨hx,hm⟩
    obtain ⟨w,hw,hle⟩ := h x.2 ⟨x,hx,rfl⟩
    exact (not_lt_of_ge (hm hw)) hle

theorem unattained_iff {r : R} {K : Set L} :
    (r,K) ∈ P.report.unattained ↔ r ∈ P.permitted ∧ (P.values r).Nonempty ∧
      (∀ v ∈ P.values r, ∃ w ∈ P.values r, w < v) ∧ K = P.strictCut r := by
  change (r ∈ P.permitted ∧ (P.scored r).Nonempty ∧ P.minimizing r = ∅ ∧ K = P.strictCut r) ↔ _
  rw [values, Set.image_nonempty]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_left (fun _ => P.no_minimum_iff)))

/-- Exhaust every permitted reference. An attained ref can have several
minimising states, but the other three statuses cannot also occur there. -/
theorem report_exhausts {r : R} (hr : r ∈ P.permitted) :
    (∃ x v, (r,x,v) ∈ P.report.minima) ∨
    r ∈ P.report.infeasible ∨ r ∈ P.report.nonfinite ∨ (r,P.strictCut r) ∈ P.report.unattained := by
  rcases (P.feasible).eq_empty_or_nonempty with h0 | h0
  · exact Or.inr (Or.inl ⟨hr,h0⟩)
  rcases (P.scored r).eq_empty_or_nonempty with h1 | h1
  · exact Or.inr (Or.inr (Or.inl ⟨hr,h0,h1⟩))
  rcases (P.minimizing r).eq_empty_or_nonempty with h2 | ⟨⟨x,v⟩,h2⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hr,h1,h2,rfl⟩))
  · exact Or.inl ⟨x,v,hr,h2⟩

/-- Attainment may consist of several states. Nevertheless the four
types of reference certificate are mutually exclusive. -/
inductive Phase where
  | attained | infeasible | nonfinite | unattained

def hasPhase (r : R) : Phase → Prop
  | .attained => ∃ x v, (r,x,v) ∈ P.report.minima
  | .infeasible => r ∈ P.report.infeasible
  | .nonfinite => r ∈ P.report.nonfinite
  | .unattained => (r,P.strictCut r) ∈ P.report.unattained

theorem unique_phase {r : R} (hr : r ∈ P.permitted) : ∃! q, P.hasPhase r q := by
  classical
  have supports_feas : (P.scored r).Nonempty → P.feasible.Nonempty :=
    fun ⟨x,h⟩ => ⟨x.1,h.1⟩
  have min_support : (P.minimizing r).Nonempty → (P.scored r).Nonempty :=
    fun ⟨x,h⟩ => ⟨x,h.1⟩
  have att_iff : P.hasPhase r .attained ↔ (P.minimizing r).Nonempty := by
    constructor
    · rintro ⟨x,v,_,h⟩
      exact ⟨(x,v),h⟩
    · rintro ⟨⟨x,v⟩,h⟩
      exact ⟨x,v,hr,h⟩
  have inf_iff : P.hasPhase r .infeasible ↔ P.feasible = ∅ :=
    ⟨fun h => h.2, fun h => ⟨hr,h⟩⟩
  have nfin_iff : P.hasPhase r .nonfinite ↔ P.feasible.Nonempty ∧ P.scored r = ∅ :=
    ⟨fun h => h.2, fun h => ⟨hr,h⟩⟩
  have unatt_iff : P.hasPhase r .unattained ↔ (P.scored r).Nonempty ∧ P.minimizing r = ∅ :=
    ⟨fun h => ⟨h.2.1,h.2.2.1⟩, fun h => ⟨hr,h.1,h.2,rfl⟩⟩
  by_cases hf : P.feasible = ∅
  · refine ⟨.infeasible,inf_iff.mpr hf,?_⟩
    intro q hq
    cases q with
    | attained => exact (Set.nonempty_iff_ne_empty.mp
        (supports_feas (min_support (att_iff.mp hq))) hf).elim
    | infeasible => rfl
    | nonfinite => exact (Set.nonempty_iff_ne_empty.mp (nfin_iff.mp hq).1 hf).elim
    | unattained => exact (Set.nonempty_iff_ne_empty.mp (supports_feas (unatt_iff.mp hq).1) hf).elim
  by_cases hs : P.scored r = ∅
  · refine ⟨.nonfinite,nfin_iff.mpr ⟨Set.nonempty_iff_ne_empty.mpr hf,hs⟩,?_⟩
    intro q hq
    cases q with
    | attained => exact (Set.nonempty_iff_ne_empty.mp (min_support (att_iff.mp hq)) hs).elim
    | infeasible => exact (hf (inf_iff.mp hq)).elim
    | nonfinite => rfl
    | unattained => exact (Set.nonempty_iff_ne_empty.mp (unatt_iff.mp hq).1 hs).elim
  by_cases ha : P.minimizing r = ∅
  · refine ⟨.unattained,unatt_iff.mpr ⟨Set.nonempty_iff_ne_empty.mpr hs,ha⟩,?_⟩
    intro q hq
    cases q with
    | attained => exact (Set.nonempty_iff_ne_empty.mp (att_iff.mp hq) ha).elim
    | infeasible => exact (hf (inf_iff.mp hq)).elim
    | nonfinite => exact (hs (nfin_iff.mp hq).2).elim
    | unattained => rfl
  · refine ⟨.attained,att_iff.mpr (Set.nonempty_iff_ne_empty.mpr ha),?_⟩
    intro q hq
    cases q with
    | attained => rfl
    | infeasible => exact (hf (inf_iff.mp hq)).elim
    | nonfinite => exact (hs (nfin_iff.mp hq).2).elim
    | unattained => exact (ha (unatt_iff.mp hq).2).elim

/-- At a nonattained case the strict lower cut agrees with the ordinary
lower-bound cut. In particular its boundary is included even if the
infimum belongs to the cost type but is not a value of any candidate. -/
theorem strictCut_eq_lowerBounds {r : R} (h : P.minimizing r = ∅) :
    P.strictCut r = lowerBounds (P.values r) := by
  ext l
  constructor
  · exact fun hl v hv => (hl v hv).le
  · intro hl v hv
    obtain ⟨w,hw,hlt⟩ := P.no_minimum_iff.mp h v hv
    exact (hl hw).trans_lt hlt

/-- A lower cut with no elements is a real option in an order without
bottom: it records unbounded descent, rather than substituting a finite
sentinel. -/
theorem strictCut_empty_iff {r : R} (h : P.minimizing r = ∅) :
    P.strictCut r = ∅ ↔ ∀ l, ∃ v ∈ P.values r, v < l := by
  classical
  rw [P.strictCut_eq_lowerBounds h, Set.eq_empty_iff_forall_notMem]
  simp only [mem_lowerBounds, not_forall, not_le, exists_prop]

/-- Regrade each reference by an independently chosen order isomorphism.
It cannot change feasibility, support, comparison, or whether a minimizer
exists. Unlike an arbitrary map, it transports the lower cut exactly. -/
def regrade {M : Type*} [LinearOrder M] (e : R → L ≃o M) : Problem R X M :=
  ⟨P.permitted,P.feasible,fun r x => (P.cost r x).map (e r)⟩

variable {M : Type*} [LinearOrder M] (e : R → L ≃o M)

theorem scored_regrade {r : R} {x : X} {v : L} :
    (x,e r v) ∈ (P.regrade e).scored r ↔ (x,v) ∈ P.scored r := by
  change (x ∈ P.feasible ∧ (P.cost r x).map (e r) = some (e r v)) ↔ _
  cases h : P.cost r x with
  | none => simp [scored,h]
  | some w => simp [scored,h,(e r).injective.eq_iff]

theorem values_regrade (r : R) :
    (P.regrade e).values r = e r '' P.values r := by
  ext m
  obtain ⟨v,rfl⟩ := (e r).surjective m
  rw [(e r).injective.mem_set_image]
  constructor
  · rintro ⟨⟨x,w⟩,h,hw⟩
    dsimp at hw
    subst w
    exact ⟨(x,v),(P.scored_regrade e).mp h,rfl⟩
  · rintro ⟨⟨x,w⟩,h,hw⟩
    dsimp at hw
    subst w
    exact ⟨(x,e r v),(P.scored_regrade e).mpr h,rfl⟩

theorem minimizing_regrade {r : R} {x : X} {v : L} :
    (x,e r v) ∈ (P.regrade e).minimizing r ↔ (x,v) ∈ P.minimizing r := by
  change ((x,e r v) ∈ (P.regrade e).scored r ∧ e r v ∈ lowerBounds ((P.regrade e).values r)) ↔ _
  rw [P.scored_regrade e, P.values_regrade e]
  refine and_congr_right (fun _ => ?_)
  constructor
  · exact fun h w hw => (e r).le_iff_le.mp (h ⟨w,hw,rfl⟩)
  · rintro h _ ⟨w,hw,rfl⟩
    exact (e r).monotone (h hw)

theorem strictCut_regrade (r : R) : (P.regrade e).strictCut r = e r '' P.strictCut r := by
  ext m
  obtain ⟨l,rfl⟩ := (e r).surjective m
  rw [(e r).injective.mem_set_image]
  change (∀ w ∈ (P.regrade e).values r, e r l < w) ↔ _
  rw [P.values_regrade e]
  constructor
  · exact fun h v hv => (e r).lt_iff_lt.mp (h _ ⟨v,hv,rfl⟩)
  · rintro h _ ⟨v,hv,rfl⟩
    exact (e r).strictMono (h v hv)

theorem regrade_minimizing_empty_iff {r : R} :
    (P.regrade e).minimizing r = ∅ ↔ P.minimizing r = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  constructor
  · exact fun h ⟨x,v⟩ hv => h (x,e r v) ((P.minimizing_regrade e).mpr hv)
  · rintro h ⟨x,m⟩ hm
    obtain ⟨v,rfl⟩ := (e r).surjective m
    exact h (x,v) ((P.minimizing_regrade e).mp hm)

theorem regrade_scored_empty_iff {r : R} :
    (P.regrade e).scored r = ∅ ↔ P.scored r = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  constructor
  · exact fun h ⟨x,v⟩ hv => h (x,e r v) ((P.scored_regrade e).mpr hv)
  · rintro h ⟨x,m⟩ hm
    obtain ⟨v,rfl⟩ := (e r).surjective m
    exact h (x,v) ((P.scored_regrade e).mp hm)

/-- Both boundary slots transport, and every minimum transports with its
score. The last statement gives the whole unattained class with its cut,
not just equality of occurrence. -/
theorem report_regrade (r : R) :
    (∀ x v, (r,x,e r v) ∈ (P.regrade e).report.minima ↔ (r,x,v) ∈ P.report.minima) ∧
    (r ∈ (P.regrade e).report.infeasible ↔ r ∈ P.report.infeasible) ∧
    (r ∈ (P.regrade e).report.nonfinite ↔ r ∈ P.report.nonfinite) ∧
    (∀ K, (r,K) ∈ (P.regrade e).report.unattained ↔
      ∃ C, (r,C) ∈ P.report.unattained ∧ K = e r '' C) := by
  refine ⟨fun x v => and_congr_right (fun _ => P.minimizing_regrade e), Iff.rfl, ?_, ?_⟩
  · exact and_congr_right (fun _ => and_congr_right (fun _ => P.regrade_scored_empty_iff e))
  · intro K
    change (r ∈ P.permitted ∧ ((P.regrade e).scored r).Nonempty ∧
      (P.regrade e).minimizing r = ∅ ∧ K = (P.regrade e).strictCut r) ↔ _
    have hs : ((P.regrade e).scored r).Nonempty ↔ (P.scored r).Nonempty :=
      Set.nonempty_iff_ne_empty.trans
        ((not_congr (P.regrade_scored_empty_iff e)).trans Set.nonempty_iff_ne_empty.symm)
    rw [hs, P.regrade_minimizing_empty_iff e, P.strictCut_regrade e]
    constructor
    · rintro ⟨h₀,h₁,h₂,h₃⟩
      exact ⟨P.strictCut r,⟨h₀,h₁,h₂,rfl⟩,h₃⟩
    · rintro ⟨C,⟨h₀,h₁,h₂,hC⟩,h₃⟩
      change C = P.strictCut r at hC
      exact ⟨h₀,h₁,h₂,h₃.trans (congrArg (fun c => e r '' c) hC)⟩

end Problem

namespace Problem
variable {R X L : Type*} (P : Problem R X L)

/-- The cut determines a concrete infimum whenever the cost order supports
one and the nonempty score range is bounded below. For complete extended
orders, boundedness is automatic. -/
theorem cut_records_sInf [ConditionallyCompleteLinearOrder L] {r : R}
    (h : P.minimizing r = ∅) (hne : (P.values r).Nonempty)
    (hb : BddBelow (P.values r)) :
    P.strictCut r = Iic (sInf (P.values r)) := by
  rw [P.strictCut_eq_lowerBounds h]
  ext l
  exact (le_csInf_iff hb hne).symm

end Problem

/-- A separate additive constant in each reference changes only the
units of its recorded scores, not the states or its boundary status. -/
def shiftIso (a : ℝ) : ℝ ≃o ℝ where
  toFun x := x + a
  invFun x := x - a
  left_inv := by intro x; ring
  right_inv := by intro x; ring
  map_rel_iff' := by simp

theorem constant_shift_minima_and_cut {R X : Type*} (P : Problem R X ℝ)
    (a : R → ℝ) (r : R) :
    let Q := P.regrade (fun r => shiftIso (a r))
    (∀ x v, (r,x,v + a r) ∈ Q.report.minima ↔ (r,x,v) ∈ P.report.minima) ∧
    Q.strictCut r = (fun x => x + a r) '' P.strictCut r := by
  exact ⟨(P.report_regrade (fun r => shiftIso (a r)) r).1,
    P.strictCut_regrade (fun r => shiftIso (a r)) r⟩

/-- Exclude positive infinity as a failed finite comparison, while
retaining any allowed negative-infinite score as the bottom of the
extended order. The distinction is explicit rather than convention by
accident. -/
noncomputable def fromExtended {R X : Type*} (allowed : Set R) (C : Set X)
    (score : R → X → EReal) : Problem R X EReal := by
  classical
  exact ⟨allowed,C,fun r x => if score r x = ⊤ then none else some (score r x)⟩

theorem fromExtended_infinite_iff {R X : Type*} {allowed : Set R} {C : Set X}
    {score : R → X → EReal} {r : R} (hr : r ∈ allowed) (hC : C.Nonempty) :
    r ∈ (fromExtended allowed C score).report.nonfinite ↔ ∀ x ∈ C, score r x = ⊤ := by
  classical
  rw [Problem.nonfinite_iff]
  change (r ∈ allowed ∧ C.Nonempty ∧ ∀ x ∈ C,
    (if score r x = ⊤ then none else some (score r x)) = none) ↔ _
  simp [hr,hC]

/-! ## The finite relative-entropy report is an instance -/

open Foundation.Information

noncomputable def finiteKLProblem {ι R : Type*} [Fintype ι] (allowed : Set R)
    (ref : R → ι → ℝ) (C : Set (ι → ℝ)) : Problem R (ι → ℝ) ℝ := by
  classical
  exact ⟨allowed,C,fun r x => if x ∈ C ∧ Dominated x (ref r) then some (kl x (ref r)) else none⟩

theorem finiteKL_complete_iff {ι R : Type*} [Fintype ι] (allowed : Set R)
    (ref : R → ι → ℝ) (C : Set (ι → ℝ)) {r : R} {x : ι → ℝ} :
    (r,x,kl x (ref r)) ∈ (finiteKLProblem allowed ref C).report.minima ↔
      r ∈ allowed ∧ x ∈ completions (ref r) C := by
  classical
  rw [Problem.point_iff]
  change (r ∈ allowed ∧ x ∈ C ∧
    (if x ∈ C ∧ Dominated x (ref r) then some (kl x (ref r)) else none) = some (kl x (ref r)) ∧
    ∀ y ∈ C, ∀ w,
      (if y ∈ C ∧ Dominated y (ref r) then some (kl y (ref r)) else none) = some w →
      kl x (ref r) ≤ w) ↔
    r ∈ allowed ∧ (x ∈ C ∧ Dominated x (ref r)) ∧
      ∀ y, (y ∈ C ∧ Dominated y (ref r)) → kl x (ref r) ≤ kl y (ref r)
  by_cases hx : x ∈ C ∧ Dominated x (ref r)
  · simp only [hx, and_true, ite_true, true_and]
    refine and_congr_right (fun _ => ?_)
    refine ⟨fun h y hy => h y hy.1 _ (by simp [hy]), ?_⟩
    intro h y hy w hw
    by_cases hdom : Dominated y (ref r)
    · simp only [hy,hdom,and_self,ite_true,Option.some.injEq] at hw
      exact hw ▸ h y ⟨hy,hdom⟩
    · simp [hdom] at hw
  · simp [hx]

/-- If each feasible object is a probability law, positive rescaling of
each reference independently is *exactly* a regrading of this report.
The shift for the score and cut is negative log scale, not equality of
the displayed numerical boundary. -/
theorem finiteKL_reference_scale {ι R : Type*} [Fintype ι] (allowed : Set R)
    (ref : R → ι → ℝ) (C : Set (ι → ℝ)) (hc : ∀ q ∈ C, IsLaw q)
    (a : R → ℝ) (apos : ∀ r, 0 < a r) :
    finiteKLProblem allowed (fun r i => a r * ref r i) C =
      (finiteKLProblem allowed ref C).regrade (fun r => shiftIso (-Real.log (a r))) := by
  classical
  apply congrArg (Problem.mk allowed C)
  funext r x
  have he : Dominated x (fun i => a r * ref r i) ↔ Dominated x (ref r) := by
    simp [Dominated,(apos r).ne']
  change (if x ∈ C ∧ Dominated x (fun i => a r * ref r i) then
      some (kl x (fun i => a r * ref r i)) else none) =
    (if x ∈ C ∧ Dominated x (ref r) then some (kl x (ref r)) else none).map
      (shiftIso (-Real.log (a r)))
  rw [he]
  by_cases hx : x ∈ C ∧ Dominated x (ref r)
  · simp [hx,show (shiftIso (-Real.log (a r))) (kl x (ref r)) =
      kl x (ref r) - Real.log (a r) by simp [shiftIso,sub_eq_add_neg],
      kl_scale_reference (hc x hx.1) hx.2 (apos r)]
  · simp [hx]

#print axioms finiteKL_complete_iff
#print axioms finiteKL_reference_scale
#print axioms Problem.unique_phase
#print axioms fromExtended_infinite_iff
#print axioms Problem.point_iff
#print axioms Problem.nonfinite_iff
#print axioms Problem.unattained_iff
#print axioms Problem.report_exhausts
#print axioms Problem.no_minimum_iff
#print axioms Problem.strictCut_empty_iff
#print axioms Problem.cut_records_sInf
#print axioms Problem.report_regrade
#print axioms constant_shift_minima_and_cut

end Foundation.CompletionCertificate
