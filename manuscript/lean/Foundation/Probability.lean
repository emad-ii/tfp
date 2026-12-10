import Foundation.Refinement
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Analytic and finite Boolean components of Intelligent Epistemology §9. -/

namespace Foundation.Probability

open Set
open scoped BigOperators

/-- The one-variable part of §9.3. Use the target interval as the codomain. -/
theorem section_continuous {I J : Type*} [LinearOrder I] [TopologicalSpace I]
    [OrderTopology I] [LinearOrder J] [TopologicalSpace J] [OrderTopology J]
    [DenselyOrdered J] {v : I → J} (hm : Monotone v) (hd : DenseRange v) :
    Continuous v :=
  hm.continuous_of_denseRange hd

private theorem continuous_binary_real {X : Type*} [PseudoMetricSpace X] {F : ℝ → X → ℝ}
    (hm : ∀ y, Monotone (fun x => F x y))
    (hx : ∀ y, Continuous (fun x => F x y)) (hy : ∀ x, Continuous (F x)) :
    Continuous (fun p : ℝ × X => F p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨d, hd, hdx⟩ := (Metric.continuousAt_iff.mp ((hx y).continuousAt (x := x))) (ε/2) (by positivity)
  obtain ⟨l, hl, hyl⟩ := (Metric.continuousAt_iff.mp ((hy (x-d/2)).continuousAt (x := y))) (ε/2) (by positivity)
  obtain ⟨u, hu, hyu⟩ := (Metric.continuousAt_iff.mp ((hy (x+d/2)).continuousAt (x := y))) (ε/2) (by positivity)
  refine ⟨min (d/2) (min l u), by positivity, ?_⟩
  rintro ⟨a,b⟩ hab
  rw [Prod.dist_eq, max_lt_iff] at hab
  have ha := abs_lt.mp (show |a-x| < d/2 from hab.1.trans_le (min_le_left _ _))
  have hb := hab.2.trans_le (min_le_right _ _)
  have ll := hdx (x := x-d/2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have uu := hdx (x := x+d/2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have bl := hyl (hb.trans_le (min_le_left _ _))
  have bu := hyu (hb.trans_le (min_le_right _ _))
  have ml := hm b (show x-d/2 ≤ a by linarith [ha.1])
  have mu := hm b (show a ≤ x+d/2 by linarith [ha.2])
  simp only [Real.dist_eq, abs_lt] at ll uu bl bu ⊢
  dsimp at ml mu ll uu ⊢
  constructor <;> linarith [ll.1, bl.1, uu.2, bu.2]

/-- Rectangle squeeze for §9.3, including both ends of the closed first interval. The
second metric space can itself be a closed interval. Each section may use its own range
in `section_continuous`. -/
theorem joint_continuity {a b : ℝ} (hab : a ≤ b) {X : Type*} [PseudoMetricSpace X]
    {F : Icc a b → X → ℝ} (hm : ∀ y, Monotone (fun x => F x y))
    (hx : ∀ y, Continuous (fun x => F x y)) (hy : ∀ x, Continuous (F x)) :
    Continuous (fun p : Icc a b × X => F p.1 p.2) := by
  let proj := Set.projIcc a b hab
  have h := continuous_binary_real (F := fun x y => F (proj x) y)
    (fun y => (hm y).comp (Set.monotone_projIcc hab))
    (fun y => (hx y).comp continuous_projIcc) (fun x => hy (proj x))
  have e := h.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_snd : Continuous (fun p : Icc a b × X => p.2)))
  simpa only [Function.comp_def, proj, Set.projIcc_val] using e

/-- Each section uses the interval that it realises, including a singleton for a constant
section at an absorbing boundary. -/
def DenseSectionRange {I : Type*} [TopologicalSpace I] (f : I → ℝ) : Prop :=
  ∃ l u : ℝ, ∃ within : ∀ x, f x ∈ Icc l u,
    DenseRange (fun x => (⟨f x, within x⟩ : Icc l u))

private theorem continuous_of_section_range {I : Type*} [LinearOrder I] [TopologicalSpace I]
    [OrderTopology I] {f : I → ℝ} (hm : Monotone f) (h : DenseSectionRange f) :
    Continuous f := by
  obtain ⟨l, u, hf, hd⟩ := h
  exact continuous_subtype_val.comp (section_continuous
    (show Monotone (fun x => (⟨f x, hf x⟩ : Icc l u)) from fun _ _ hxy => hm hxy) hd)

/-- Theorem 9.3 for closed real input intervals, with explicit operational richness
in the two families of sections. Strict increase may be weakened to monotonicity. -/
theorem continuous_of_operational_richness {a b c d : ℝ} (hab : a ≤ b)
    {F : Icc a b → Icc c d → ℝ}
    (hmx : ∀ y, Monotone (fun x => F x y)) (hmy : ∀ x, Monotone (F x))
    (hrx : ∀ y, DenseSectionRange (fun x => F x y)) (hry : ∀ x, DenseSectionRange (F x)) :
    Continuous (fun p : Icc a b × Icc c d => F p.1 p.2) :=
  joint_continuity hab hmx
    (fun y => continuous_of_section_range (hmx y) (hrx y))
    (fun x => continuous_of_section_range (hmy x) (hry x))

/-- If the literal interval hypotheses of Theorem 9.5 allow a singleton, even the
stronger unconditional strict monotonicity of all sections is vacuously satisfied.
The two requested endpoint calibrations are incompatible. The rich branch excludes this
case by supplying two distinct endpoint marks. -/
theorem singleton_conjunction_no_endpoint_regraduation :
    let I := Icc (0 : ℝ) 0
    let e : I := ⟨0, le_rfl, le_rfl⟩
    ∃ F : I → I → I, Continuous (fun p : I × I => F p.1 p.2) ∧
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x, F x e = x ∧ F e x = x ∧ F x e = e) ∧
      (∀ y, StrictMono (fun x => F x y) ∧ StrictMono (F y)) ∧
      ¬ ∃ g : I → ℝ, g e = 0 ∧ g e = 1 := by
  dsimp only
  let e : Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
  have unique (x : Icc (0 : ℝ) 0) : x = e :=
    Subtype.ext (le_antisymm x.property.2 x.property.1)
  have strict : StrictMono (fun _ : Icc (0 : ℝ) 0 => e) := by
    intro x y h
    rw [unique x, unique y] at h
    exact h
  refine ⟨fun _ _ => e, continuous_const, fun _ _ _ => rfl,
    fun x => ⟨(unique x).symm, (unique x).symm, rfl⟩, fun _ => ⟨strict, strict⟩, ?_⟩
  rintro ⟨g,h0,h1⟩
  exact zero_ne_one (h0.symm.trans h1)

/-- Local additivity determines a section on the entire unit interval. -/
theorem unit_cauchy {f : ℝ → ℝ} (hm : MonotoneOn f (Icc 0 1))
    (ha : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → f (x + y) = f x + f y)
    {x : ℝ} (hx : x ∈ Icc 0 1) : f x = f 1 * x := by
  have hzero : f 0 = 0 := by
    have := ha 0 0 le_rfl le_rfl (by norm_num)
    simp only [add_zero] at this
    linarith
  have hrat (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 1) : f q = f 1 * q := by
    have hadd (a b : ℚ) (ha' : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
        f ((a+b : ℚ) : ℝ) = f a + f b := by
      rw [Rat.cast_add]
      apply ha <;> exact_mod_cast ‹_›
    have hqr : q ∈ Icc (0 : ℚ) 1 := ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
    simpa only [Rat.cast_one] using RefinementGrid.rational_cauchy (fun r : ℚ => f r) hadd q hqr
  have hlower : 0 ≤ f x := hzero ▸ hm (by constructor <;> norm_num) hx hx.1
  have hupper : f x ≤ f 1 := hm hx (by constructor <;> norm_num) hx.2
  rcases lt_or_eq_of_le (hlower.trans hupper) with hp | hp
  · have ht : f x / f 1 ∈ Icc 0 1 :=
      ⟨div_nonneg hlower hp.le, (div_le_one hp).2 hupper⟩
    suffices f x / f 1 = x by
      linarith [(div_eq_iff hp.ne').1 this]
    apply le_antisymm
    · by_contra! h
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
      have hq : (q : ℝ) ∈ Icc 0 1 := ⟨hx.1.trans h1.le, h2.le.trans ht.2⟩
      have hval := hm hx hq h1.le
      rw [hrat q hq] at hval
      linarith [(lt_div_iff₀ hp).1 h2]
    · by_contra! h
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
      have hq : (q : ℝ) ∈ Icc 0 1 := ⟨ht.1.trans h1.le, h2.le.trans hx.2⟩
      have hval := hm hq hx h2.le
      rw [hrat q hq] at hval
      linarith [(div_lt_iff₀ hp).1 h1]
  · rw [← hp, zero_mul]
    linarith

/-- Lemma 9.4 with its stated, open positive domain. Values at zero and below are unused. -/
theorem monotone_cauchy_positive {f : ℝ → ℝ} (hm : MonotoneOn f (Ioi 0))
    (ha : ∀ x y : ℝ, 0 < x → 0 < y → f (x + y) = f x + f y)
    {x : ℝ} (hx : 0 < x) : f x = f 1 * x := by
  let t := max x 1
  have htx : x ≤ t := le_max_left _ _
  have ht1 : 1 ≤ t := le_max_right _ _
  have ht : 0 < t := hx.trans_le htx
  let g := fun u : ℝ => f (t*u + 1) - f 1
  have hgm : MonotoneOn g (Icc 0 1) := by
    intro a ha' b hb hab
    have ha0 := mul_nonneg ht.le ha'.1
    have hb0 := mul_nonneg ht.le hb.1
    exact sub_le_sub_right (hm (show 0 < t*a+1 by linarith)
      (show 0 < t*b+1 by linarith) (by linarith [mul_le_mul_of_nonneg_left hab ht.le])) _
  have hga (a b : ℝ) (ha' : 0 ≤ a) (hb : 0 ≤ b) (_ : a+b ≤ 1) : g (a+b) = g a + g b := by
    have hA : 0 < t*a + 1 := by positivity
    have hB : 0 < t*b + 1 := by positivity
    have hC : 0 < t*(a+b) + 1 := by positivity
    have e := ha _ _ hA hB
    rw [show t*a+1+(t*b+1) = (t*(a+b)+1)+1 by ring, ha _ _ hC zero_lt_one] at e
    dsimp [g]
    linarith
  have eval (z : ℝ) (hz : 0 < z) (hzt : z ≤ t) : f z = g 1 * (z / t) := by
    have e := unit_cauchy hgm hga (x := z/t) ⟨div_nonneg hz.le ht.le, (div_le_one ht).2 hzt⟩
    have e' : t * (z/t) = z := by field_simp
    change f (t*(z/t)+1) - f 1 = _ at e
    rwa [e', ha z 1 hz zero_lt_one, add_sub_cancel_right] at e
  rw [eval x hx htx, eval 1 zero_lt_one ht1]
  ring

/-- In an additive coordinate, a monotone distributive conjunction is ordinary multiplication.
Only pairs whose disjoint sum is at most one have to distribute. -/
theorem distributive_conjunction {op : ℝ → ℝ → ℝ}
    (hm : ∀ z ∈ Icc (0 : ℝ) 1, MonotoneOn (op z) (Icc 0 1))
    (hd : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 →
      op z (x+y) = op z x + op z y)
    (hi : ∀ z ∈ Icc (0 : ℝ) 1, op z 1 = z)
    {z x : ℝ} (hz : z ∈ Icc 0 1) (hx : x ∈ Icc 0 1) : op z x = z*x := by
  simpa [hi z hz] using unit_cauchy (hm z hz) (hd z hz) hx

/-- Last step of Lemma 9.6. Multiplicative, endpoint-preserving, strictly increasing
recalibrations of the real unit interval are exactly positive powers in this direction. -/
theorem multiplicative_calibration_is_power {h : ℝ → ℝ} (hm : StrictMonoOn h (Icc 0 1))
    (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hmul : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, h (x*y) = h x * h y) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc (0 : ℝ) 1, h x = x ^ m := by
  let u (t : ℝ) := Real.exp (-t)
  have hu (t : ℝ) (ht : 0 ≤ t) : u t ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have pos (x : ℝ) (hx : x ∈ Icc 0 1) (hp : 0 < x) : 0 < h x := by
    rw [← h0]
    exact hm (by constructor <;> norm_num) hx hp
  let f (t : ℝ) := - Real.log (h (u t))
  have fm : MonotoneOn f (Ioi 0) := by
    intro a ha b hb hab
    apply neg_le_neg
    apply Real.log_le_log (pos _ (hu _ hb.le) (Real.exp_pos _))
    exact hm.monotoneOn (hu _ hb.le) (hu _ ha.le) (Real.exp_le_exp.mpr (neg_le_neg hab))
  have fa (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : f (a+b) = f a + f b := by
    have eu : u (a+b) = u a * u b := by simp [u, Real.exp_add, mul_comm]
    simp only [f, eu, hmul _ (hu _ ha.le) _ (hu _ hb.le),
      Real.log_mul (pos _ (hu _ ha.le) (Real.exp_pos _)).ne'
        (pos _ (hu _ hb.le) (Real.exp_pos _)).ne', neg_add]
  have fp : 0 < f 1 := by
    apply neg_pos.mpr (Real.log_neg (pos _ (hu _ zero_le_one) (Real.exp_pos _)) _)
    exact (hm (hu _ zero_le_one) (by constructor <;> norm_num)
      (Real.exp_lt_one_iff.mpr (by norm_num))).trans_eq h1
  refine ⟨f 1, fp, ?_⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hzero | hpos
  · rw [← hzero, h0, Real.zero_rpow fp.ne']
  rcases eq_or_lt_of_le hx.2 with hone | hlt
  · rw [hone, h1, Real.one_rpow]
  have hsl := monotone_cauchy_positive fm fa (neg_pos.mpr (Real.log_neg hpos hlt))
  have ex : u (-Real.log x) = x := by simp [u, Real.exp_log hpos]
  change -Real.log (h (u (-Real.log x))) = f 1 * -Real.log x at hsl
  rw [ex] at hsl
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_log (pos x hx hpos)]
  congr 1
  linarith

/-- An additive coordinate on the finite Boolean algebra. Positivity and normalisation
are inputs. Zero probability for some atoms is allowed. -/
structure FiniteValuation (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  value : Finset Ω → ℝ
  nonneg : ∀ a, 0 ≤ value a
  total : value Finset.univ = 1
  disjoint_add : ∀ a b, Disjoint a b → value (a ∪ b) = value a + value b

namespace FiniteValuation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (v : FiniteValuation Ω)

/-- Any specified nonnegative normalised weight vector attains the finite valuation laws. -/
noncomputable def ofWeights (w : Ω → ℝ) (hn : ∀ i, 0 ≤ w i) (ht : (∑ i, w i) = 1) :
    FiniteValuation Ω where
  value := fun a => ∑ i ∈ a, w i
  nonneg := fun _ => Finset.sum_nonneg fun i _ => hn i
  total := ht
  disjoint_add := fun _ _ h => Finset.sum_union h

/-- Even strict positivity and all finite valuation laws leave different priors
on the very same two labelled atoms. -/
theorem two_positive_priors : ∃ v w : FiniteValuation Bool,
    (∀ i, 0 < v.value {i} ∧ 0 < w.value {i}) ∧
    v.value {true} = 1/3 ∧ w.value {true} = 2/3 := by
  let p (i : Bool) : ℝ := if i then 1/3 else 2/3
  let q (i : Bool) : ℝ := if i then 2/3 else 1/3
  refine ⟨ofWeights p (by intro i; cases i <;> norm_num [p]) (by norm_num [p, Fintype.sum_bool]),
    ofWeights q (by intro i; cases i <;> norm_num [q]) (by norm_num [q, Fintype.sum_bool]), ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [ofWeights, p, q]
  · simp [ofWeights, p]
  · simp [ofWeights, q]

theorem empty : v.value ∅ = 0 := by
  have h := v.disjoint_add ∅ ∅ (by simp)
  simp only [Finset.empty_union] at h
  linarith

theorem sum_atoms (s : Finset Ω) : v.value s = ∑ i ∈ s, v.value {i} := by
  induction s using Finset.induction_on with
  | empty => simpa using v.empty
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← v.disjoint_add _ _ (Finset.disjoint_singleton_left.mpr ha)]
    simp

/-- The valuation determines its unique normalised atom weights. -/
theorem unique_atom_representation :
    ∃! w : Ω → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ s, v.value s = ∑ i ∈ s, w i := by
  refine ⟨fun i => v.value {i}, ⟨fun i => v.nonneg _, (v.sum_atoms _).symm.trans v.total,
    v.sum_atoms⟩, ?_⟩
  intro w hw
  funext i
  simpa using (hw.2.2 {i}).symm

/-- Ratio conditioning is defined only for a positive-mass context. -/
noncomputable def cond (a : Finset Ω) (c : {s : Finset Ω // 0 < v.value s}) : ℝ :=
  v.value (a ∩ c.val) / v.value c.val

/-- The ordered product rule retains both definedness conditions. -/
theorem conditional_product (a b : Finset Ω) (c : {s : Finset Ω // 0 < v.value s})
    (ha : 0 < v.value (a ∩ c.val)) :
    v.cond (a ∩ b) c = v.cond a c * v.cond b ⟨a ∩ c.val, ha⟩ := by
  have hset : (a ∩ b) ∩ c.val = b ∩ (a ∩ c.val) := by ext; simp [and_left_comm]
  simp only [cond, hset]
  field_simp [ha.ne', c.property.ne']

theorem conditional_sum (a b : Finset Ω) (c : {s : Finset Ω // 0 < v.value s}) :
    v.cond (a ∪ b) c = v.cond a c + v.cond b c - v.cond (a ∩ b) c := by
  have hu : (a ∪ b) ∩ c.val = (a ∩ c.val) ∪ (b ∩ c.val) := by
    ext; simp [or_and_right]
  have hi : (a ∩ b) ∩ c.val = (a ∩ c.val) ∩ (b ∩ c.val) := by
    ext; simp only [Finset.mem_inter]; tauto
  have h := Finset.sum_union_inter (s₁ := a ∩ c.val) (s₂ := b ∩ c.val) (f := fun i => v.value {i})
  simp only [← v.sum_atoms] at h
  simp only [cond, hu, hi]
  rw [← add_div, ← sub_div]
  congr 1
  linarith

theorem conditional_complement (a : Finset Ω) (c : {s : Finset Ω // 0 < v.value s}) :
    v.cond aᶜ c = 1 - v.cond a c := by
  have hu : (aᶜ ∩ c.val) ∪ (a ∩ c.val) = c.val := by
    ext; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hd : Disjoint (aᶜ ∩ c.val) (a ∩ c.val) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hi).1) (Finset.mem_inter.mp hi').1
  have h := v.disjoint_add _ _ hd
  rw [hu] at h
  dsimp [cond]
  field_simp [c.property.ne']
  linarith

end FiniteValuation

/-- Boolean observations on a scalar scale with coherent rational refinements.
A positive observation supplies the refined context. The conjunction input is the
raw scalar operation. Its numerical form will be a theorem. -/
structure BooleanReadout (S E C : Type*) [LinearOrder S] [TopologicalSpace S]
    [BooleanAlgebra E] (G : RefinementGrid S) where
  read : C → E → S
  top : ∀ c, read c ⊤ = G.mark ⟨1, by constructor <;> norm_num⟩
  union_refined : ∀ c a b, Disjoint a b →
    (read c a, read c b, read c (a ⊔ b)) ∈ closure G.rationalSums
  compose : S → S → S
  continuous_section : ∀ z, Continuous (compose z)
  unit : ∀ z, compose z (G.mark ⟨1, by constructor <;> norm_num⟩) = z
  distribute : ∀ z (a b c : RationalUnit), (a : ℚ) + b = c →
    (compose z (G.mark a), compose z (G.mark b), compose z (G.mark c)) ∈ closure G.rationalSums
  after : ∀ c a, 0 < G.coordinate (read c a) → C
  meet : ∀ c a b h, read c (a ⊓ b) = compose (read c a) (read (after c a h) b)

namespace BooleanReadout

variable {S E C : Type*} [LinearOrder S] [TopologicalSpace S] [OrderTopology S]
  [BooleanAlgebra E] {G : RefinementGrid S} (B : BooleanReadout S E C G)

noncomputable def probability (c : C) (a : E) : ℝ := G.coordinate (B.read c a)

omit [OrderTopology S] in
theorem probability_top (c : C) : B.probability c ⊤ = 1 := by
  rw [probability, B.top, G.coordinate_mark]; norm_num

theorem probability_disjoint (c : C) {a b : E} (h : Disjoint a b) :
    B.probability c (a ⊔ b) = B.probability c a + B.probability c b :=
  G.additive_of_common_refinement (B.union_refined c a b h)

/-- The three laws of §9.2 on this specified common-refinement domain. The event
algebra can be infinite. The single coordinate preserves comparison in all contexts. -/
theorem probability_representation [Nontrivial S] :
    StrictMono G.coordinate ∧ Continuous G.coordinate ∧
    (∀ c a b h, B.probability c (a ⊓ b) =
      B.probability c a * B.probability (B.after c a h) b) ∧
    (∀ c a b, B.probability c (a ⊔ b) =
      B.probability c a + B.probability c b - B.probability c (a ⊓ b)) ∧
    (∀ c a, B.probability c aᶜ = 1 - B.probability c a) := by
  refine ⟨G.strictMono_coordinate, G.continuous_coordinate, ?_, ?_, ?_⟩
  · intro c a b h
    change G.coordinate (B.read c (a ⊓ b)) = _
    rw [B.meet c a b h]
    exact G.conjunction_from_distributivity B.compose B.continuous_section B.unit B.distribute _ _
  · intro c a b
    have hu := B.probability_disjoint c (disjoint_sdiff_self_right : Disjoint a (b \ a))
    have hb := B.probability_disjoint c (disjoint_inf_sdiff : Disjoint (b ⊓ a) (b \ a))
    rw [sup_sdiff_self] at hu
    rw [sup_inf_sdiff, inf_comm] at hb
    linarith
  · intro c a
    have h := B.probability_disjoint c (disjoint_compl_right : Disjoint a aᶜ)
    rw [sup_compl_eq_top, B.probability_top] at h
    linarith

/-- On a finite powerset the same coordinate gives a normalised atom representation. -/
noncomputable def valuation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : BooleanReadout S (Finset Ω) C G) (c : C) : FiniteValuation Ω where
  value := F.probability c
  nonneg := fun a => (G.coordinate_mem (F.read c a)).1
  total := F.probability_top c
  disjoint_add := fun _ _ h => F.probability_disjoint c h

end BooleanReadout

namespace FiniteValuation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (v : FiniteValuation Ω)

private theorem monotone_mass {a b : Finset Ω} (h : a ⊆ b) : v.value a ≤ v.value b := by
  rw [v.sum_atoms a, v.sum_atoms b]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => v.nonneg {i})

private noncomputable def reading (c : {s : Finset Ω // 0 < v.value s}) (a : Finset Ω) : unitInterval :=
  ⟨v.cond a c, div_nonneg (v.nonneg _) c.property.le,
    (div_le_one c.property).mpr (v.monotone_mass Finset.inter_subset_right)⟩

private theorem positive_intersection {c : {s : Finset Ω // 0 < v.value s}} {a : Finset Ω}
    (h : 0 < RefinementGrid.realUnit.coordinate (v.reading c a)) :
    0 < v.value (a ∩ c.val) := by
  rw [RefinementGrid.realUnit_coordinate] at h
  exact (div_pos_iff_of_pos_right c.property).mp h

/-- Every finite prior realises the full readout structure with its own positive contexts.
In particular the refinement assumptions, product law and positivity guards are jointly
satisfiable for every given normalised mass vector. -/
noncomputable def asBooleanReadout : BooleanReadout unitInterval (Finset Ω)
    {s : Finset Ω // 0 < v.value s} RefinementGrid.realUnit where
  read := v.reading
  top := by
    intro c
    apply Subtype.ext
    change v.value (Finset.univ ∩ c.val) / v.value c.val = ((1 : ℚ) : ℝ)
    simp [c.property.ne']
  union_refined := by
    intro c a b hd
    apply RefinementGrid.realUnit_sum
    change v.cond (a ∪ b) c = v.cond a c + v.cond b c
    rw [v.conditional_sum, Finset.disjoint_iff_inter_eq_empty.mp hd]
    simp [cond, v.empty]
  compose := (· * ·)
  continuous_section := fun z => continuous_const.mul continuous_id
  unit := by
    intro z
    apply Subtype.ext
    change (z : ℝ) * ((1 : ℚ) : ℝ) = (z : ℝ)
    simp
  distribute := by
    intro z a b c h
    apply RefinementGrid.realUnit_sum
    change z.val * (c.val : ℝ) = z.val * (a.val : ℝ) + z.val * (b.val : ℝ)
    rw [← h, Rat.cast_add, mul_add]
  after := fun c a h => ⟨a ∩ c.val, v.positive_intersection h⟩
  meet := by
    intro c a b h
    apply Subtype.ext
    exact v.conditional_product a b c (v.positive_intersection h)

theorem probability_of_readout (c : {s : Finset Ω // 0 < v.value s}) (a : Finset Ω) :
    v.asBooleanReadout.probability c a = v.cond a c := RefinementGrid.realUnit_coordinate _

end FiniteValuation

end Foundation.Probability
