import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Construction of the disjoint-additive coordinate in §9.6 from its ordered rational
refinement grid. Joint approximation is stated on the graph of the partial operation. -/

namespace Foundation.Probability

open Set

abbrev RationalUnit := Icc (0 : ℚ) 1

/-- The marks represent equal rational subdivisions and their coherent common refinements.
The same rational mark has a single value at every presentation. -/
structure RefinementGrid (S : Type*) [LinearOrder S] where
  mark : RationalUnit → S
  ordered : StrictMono mark
  least : ∀ x, mark ⟨0, by constructor <;> norm_num⟩ ≤ x
  between : ∀ x y : S, x < y → ∃ q, x < mark q ∧ mark q < y

namespace RefinementGrid

variable {S : Type*} [LinearOrder S] (G : RefinementGrid S)

private def cut (x : S) : Set ℝ := {r | ∃ q : RationalUnit, r = ((q : ℚ) : ℝ) ∧ G.mark q ≤ x}

private theorem cut_nonempty (x : S) : (G.cut x).Nonempty :=
  ⟨0, ⟨⟨0, by constructor <;> norm_num⟩, by simp, G.least x⟩⟩

private theorem cut_bounded (x : S) : BddAbove (G.cut x) := by
  refine ⟨1, ?_⟩
  rintro r ⟨q, rfl, _⟩
  exact_mod_cast q.property.2

/-- The real coordinate is determined by the lower rational marks at the given scalar. -/
noncomputable def coordinate (x : S) : ℝ := sSup (G.cut x)

theorem coordinate_mem (x : S) : G.coordinate x ∈ Icc 0 1 := by
  constructor
  · apply le_csSup (G.cut_bounded x)
    exact ⟨⟨0, by constructor <;> norm_num⟩, by simp, G.least x⟩
  · apply csSup_le (G.cut_nonempty x)
    rintro r ⟨q, rfl, _⟩
    exact_mod_cast q.property.2

theorem coordinate_mark (q : RationalUnit) : G.coordinate (G.mark q) = (q : ℚ) := by
  apply le_antisymm
  · apply csSup_le (G.cut_nonempty _)
    rintro r ⟨p, rfl, h⟩
    have hp : p.val ≤ q.val := G.ordered.le_iff_le.mp h
    exact_mod_cast hp
  · exact le_csSup (G.cut_bounded _) ⟨q, rfl, le_rfl⟩

theorem monotone_coordinate : Monotone G.coordinate := by
  intro x y h
  apply csSup_le (G.cut_nonempty _)
  rintro r ⟨q, rfl, hq⟩
  exact le_csSup (G.cut_bounded _) ⟨q, rfl, hq.trans h⟩

theorem strictMono_coordinate : StrictMono G.coordinate := by
  intro x y h
  obtain ⟨p, hx, hpy⟩ := G.between x y h
  obtain ⟨q, hpq, hy⟩ := G.between (G.mark p) y hpy
  have hl := G.monotone_coordinate hx.le
  have hr := G.monotone_coordinate hy.le
  rw [G.coordinate_mark] at hl hr
  have hp : p.val < q.val := G.ordered.lt_iff_lt.mp hpq
  exact hl.trans_lt ((show ((p : ℚ) : ℝ) < (q : ℚ) by exact_mod_cast hp).trans_le hr)

noncomputable def unitCoordinate (x : S) : unitInterval := ⟨G.coordinate x, G.coordinate_mem x⟩

private theorem dense_unitCoordinate : DenseRange G.unitCoordinate := by
  apply dense_of_exists_between
  intro x y h
  obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show (x : ℝ) < (y : ℝ) from h)
  have q0 : 0 ≤ (q : ℝ) := x.property.1.trans hl.le
  have q1 : (q : ℝ) ≤ 1 := hr.le.trans y.property.2
  let r : RationalUnit := ⟨q, by exact_mod_cast And.intro q0 q1⟩
  refine ⟨G.unitCoordinate (G.mark r), ⟨_, rfl⟩, ?_, ?_⟩
  · change (x : ℝ) < G.coordinate (G.mark r)
    rwa [G.coordinate_mark]
  · change G.coordinate (G.mark r) < (y : ℝ)
    rwa [G.coordinate_mark]

variable [TopologicalSpace S] [OrderTopology S]

theorem continuous_unitCoordinate : Continuous G.unitCoordinate :=
  Monotone.continuous_of_denseRange
    (show Monotone G.unitCoordinate from fun _ _ h => G.monotone_coordinate h) G.dense_unitCoordinate

theorem continuous_coordinate : Continuous G.coordinate :=
  continuous_subtype_val.comp G.continuous_unitCoordinate

/-- A connected realised scale fills the entire real unit interval. -/
theorem surjective_unitCoordinate [PreconnectedSpace S] : Function.Surjective G.unitCoordinate := by
  intro x
  let zeroMark : RationalUnit := ⟨0, by constructor <;> norm_num⟩
  let oneMark : RationalUnit := ⟨1, by constructor <;> norm_num⟩
  apply intermediate_value_univ (G.mark zeroMark) (G.mark oneMark) G.continuous_unitCoordinate
  change G.coordinate (G.mark zeroMark) ≤ x.val ∧ x.val ≤ G.coordinate (G.mark oneMark)
  rw [G.coordinate_mark, G.coordinate_mark]
  change ((0 : ℚ) : ℝ) ≤ x.val ∧ x.val ≤ ((1 : ℚ) : ℝ)
  exact_mod_cast x.property

/-- All continuous calibrations agreeing on the rational refinements coincide. -/
theorem unique_continuous_calibration [Nontrivial S] {f : S → ℝ} (hc : Continuous f)
    (h : ∀ q, f (G.mark q) = (q : ℚ)) : f = G.coordinate := by
  have dense : DenseRange G.mark := dense_of_exists_between (fun x y hxy => by
    obtain ⟨q, hq⟩ := G.between x y hxy
    exact ⟨_, ⟨q, rfl⟩, hq⟩)
  funext x
  exact dense.induction_on x (isClosed_eq hc G.continuous_coordinate)
    (fun q => (h q).trans (G.coordinate_mark q).symm)

/-- Triples realised by coherent disjoint unions of rational parts. -/
def rationalSums : Set (S × S × S) := {t | ∃ a b c : RationalUnit,
  (a : ℚ) + (b : ℚ) = c ∧ t = (G.mark a, G.mark b, G.mark c)}

/-- Every union triple jointly approximable by rational refinement triples is additive in
the constructed coordinate. This puts the richness assumption on the *partial* operation. -/
theorem additive_of_common_refinement {x y z : S}
    (h : (x, y, z) ∈ closure G.rationalSums) :
    G.coordinate z = G.coordinate x + G.coordinate y := by
  have hz : IsClosed {t : S × S × S | G.coordinate t.2.2 = G.coordinate t.1 + G.coordinate t.2.1} :=
    isClosed_eq (G.continuous_coordinate.comp (continuous_snd.comp continuous_snd))
      ((G.continuous_coordinate.comp continuous_fst).add
        (G.continuous_coordinate.comp (continuous_fst.comp continuous_snd)))
  refine hz.closure_subset (a := (x,y,z)) (closure_mono ?_ h)
  rintro _ ⟨a,b,c,hc,rfl⟩
  change G.coordinate (G.mark c) = G.coordinate (G.mark a) + G.coordinate (G.mark b)
  simpa only [G.coordinate_mark] using (show ((c : ℚ) : ℝ) = (a : ℚ) + (b : ℚ) by exact_mod_cast hc.symm)

/-- For rational subdivisions, local additivity fixes every mark by normalisation. -/
theorem rational_cauchy (f : ℚ → ℝ)
    (ha : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f (a+b) = f a + f b)
    (q : ℚ) (hq : q ∈ Icc 0 1) : f q = f 1 * (q : ℝ) := by
  have hzero : f 0 = 0 := by
    have h := ha 0 0 le_rfl le_rfl (by norm_num)
    simp only [add_zero] at h
    linarith
  have hmul (t : ℚ) (ht : 0 ≤ t) (m : ℕ) (h : m*t ≤ 1) : f (m*t) = m * f t := by
    induction m with
    | zero => simpa using hzero
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
      rw [ha _ _ (mul_nonneg (Nat.cast_nonneg _) ht) ht h, ih (by linarith),
        Nat.cast_succ, add_mul, one_mul]
  have hden : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum := Rat.num_nonneg.mpr hq.1
  have hcast : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hnum
  have he : (q.num.toNat : ℚ) * (1 / q.den) = q := by
    rw [hcast, mul_one_div, Rat.num_div_den]
  have hd : (q.den : ℚ) * (1 / q.den) = 1 := by field_simp
  have e := hmul _ (by positivity : (0 : ℚ) ≤ 1 / q.den) q.den hd.le
  rw [hd] at e
  have m := hmul _ (by positivity : (0 : ℚ) ≤ 1 / q.den) q.num.toNat (by rw [he]; exact hq.2)
  rw [he] at m
  have er : (q : ℝ) = (q.num.toNat : ℝ) * (1 / q.den) := by
    simpa using congrArg (fun r : ℚ => (r : ℝ)) he.symm
  rw [m, e, er]
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  field_simp

/-- Normalisation and disjoint additivity on the rational refinements already fix the
calibration. Agreement with the numerical labels is a consequence. -/
theorem unique_normalized_additive_coordinate [Nontrivial S] {v : S → ℝ}
    (hc : Continuous v)
    (h1 : v (G.mark ⟨1, by constructor <;> norm_num⟩) = 1)
    (ha : ∀ a b c : RationalUnit, (a : ℚ) + b = c →
      v (G.mark c) = v (G.mark a) + v (G.mark b)) : v = G.coordinate := by
  let proj : ℚ → RationalUnit := Set.projIcc (0 : ℚ) 1 zero_le_one
  let f (q : ℚ) := v (G.mark (proj q))
  apply G.unique_continuous_calibration hc
  intro q
  have hf (a b : ℚ) (ha' : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) : f (a+b) = f a + f b := by
    apply ha
    have ma : a ∈ Icc (0 : ℚ) 1 := ⟨ha', by linarith⟩
    have mb : b ∈ Icc (0 : ℚ) 1 := ⟨hb, by linarith⟩
    have ms : a+b ∈ Icc (0 : ℚ) 1 := ⟨add_nonneg ha' hb, hs⟩
    simp [proj, Set.projIcc_of_mem, ma, mb, ms]
  have e := rational_cauchy f hf q.val q.property
  have hone : proj 1 = ⟨1, by constructor <;> norm_num⟩ := by ext; simp [proj]
  have hq : proj q.val = q := by ext; simp [proj, Set.projIcc_of_mem, q.property]
  simpa only [f, hone, hq, h1, one_mul] using e

/-- Conjunction on one side distributes over disjoint rational joins. Continuity on that
side extends the identity from equal rational subdivisions to the whole realised scale.
Every output triple used by the proof has a common-refinement witness. -/
theorem conjunction_from_distributivity [Nontrivial S] (op : S → S → S)
    (hc : ∀ z, Continuous (op z))
    (hi : ∀ z, op z (G.mark ⟨1, by constructor <;> norm_num⟩) = z)
    (hd : ∀ z (a b c : RationalUnit), (a : ℚ) + b = c →
      (op z (G.mark a), op z (G.mark b), op z (G.mark c)) ∈ closure G.rationalSums)
    (z x : S) : G.coordinate (op z x) = G.coordinate z * G.coordinate x := by
  let proj : ℚ → RationalUnit := Set.projIcc (0 : ℚ) 1 zero_le_one
  let f (q : ℚ) := G.coordinate (op z (G.mark (proj q)))
  have hf (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) : f (a+b) = f a + f b := by
    have ma : a ∈ Icc (0 : ℚ) 1 := ⟨ha, by linarith⟩
    have mb : b ∈ Icc (0 : ℚ) 1 := ⟨hb, by linarith⟩
    have ms : a+b ∈ Icc (0 : ℚ) 1 := ⟨add_nonneg ha hb, hs⟩
    apply G.additive_of_common_refinement
    apply hd
    simp [proj, Set.projIcc_of_mem, ma, mb, ms]
  have dense : DenseRange G.mark := dense_of_exists_between (fun s t hst => by
    obtain ⟨q, hq⟩ := G.between s t hst
    exact ⟨_, ⟨q, rfl⟩, hq⟩)
  refine dense.induction_on x (isClosed_eq (G.continuous_coordinate.comp (hc z))
    (continuous_const.mul G.continuous_coordinate)) ?_
  intro q
  have he := rational_cauchy f hf q.val q.property
  have hone : proj 1 = ⟨1, by constructor <;> norm_num⟩ := by
    ext; simp [proj]
  have hq : proj q.val = q := by ext; simp [proj, Set.projIcc_of_mem, q.property]
  simpa only [f, hq, hone, hi, G.coordinate_mark] using he

end RefinementGrid
/-- Dense marginal readings do not entail density of simultaneously realised pairs.
Every rational is realised in each coordinate of the diagonal experiment. -/
theorem dense_marginals_not_joint :
    DenseRange (fun q : ℚ => (q : ℝ)) ∧
    ¬ DenseRange (fun q : ℚ => ((q : ℝ), (q : ℝ))) := by
  refine ⟨Rat.denseRange_cast, ?_⟩
  intro hd
  have h : ((0 : ℝ), (1 : ℝ)) ∈ closure (range (fun q : ℚ => ((q : ℝ),(q : ℝ)))) := hd _
  have contained : range (fun q : ℚ => ((q : ℝ),(q : ℝ))) ⊆ {p : ℝ × ℝ | p.1 = p.2} := by
    rintro _ ⟨_,rfl⟩; rfl
  have e : (0 : ℝ) = 1 := (isClosed_eq continuous_fst continuous_snd).closure_subset
    (a := ((0 : ℝ), (1 : ℝ))) (closure_mono contained h)
  norm_num at e

namespace RefinementGrid

private def rationalMark (q : RationalUnit) : unitInterval :=
  ⟨(q.val : ℝ), by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩

def realUnit : RefinementGrid unitInterval where
  mark := rationalMark
  ordered := fun {p q} h => by
    change (p.val : ℝ) < (q.val : ℝ)
    exact_mod_cast (show p.val < q.val from h)
  least := fun x => by change ((0 : ℚ) : ℝ) ≤ x.val; simpa using x.property.1
  between := by
    intro x y h
    obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show x.val < y.val from h)
    have q0 : 0 ≤ (q : ℝ) := x.property.1.trans hl.le
    have q1 : (q : ℝ) ≤ 1 := hr.le.trans y.property.2
    exact ⟨⟨q, by exact_mod_cast q0, by exact_mod_cast q1⟩, hl, hr⟩

theorem realUnit_coordinate (x : unitInterval) : realUnit.coordinate x = x.val := by
  have e := realUnit.unique_continuous_calibration continuous_subtype_val (fun _ => rfl)
  exact (congrFun e x).symm

private def clipped (x y : unitInterval) : unitInterval :=
  ⟨min y.val (1-x.val), le_min y.property.1 (sub_nonneg.mpr x.property.2),
    (min_le_left _ _).trans y.property.2⟩

private def joined (x y : unitInterval) : unitInterval :=
  ⟨x.val + (clipped x y).val, add_nonneg x.property.1 (clipped x y).property.1,
    by have h := min_le_right y.val (1-x.val); change x.val + min y.val (1-x.val) ≤ 1; linarith⟩

/-- On the ordinary scale, every admissible disjoint sum triple admits joint rational
approximants, including sums on the top face. -/
theorem realUnit_sum {x y z : unitInterval} (hs : z.val = x.val + y.val) :
    (x,y,z) ∈ closure realUnit.rationalSums := by
  have dense : DenseRange realUnit.mark :=
    dense_of_exists_between (fun a b h => by
      obtain ⟨q, hq⟩ := realUnit.between a b h
      exact ⟨_, ⟨q,rfl⟩, hq⟩)
  have clipCont : Continuous (fun p : unitInterval × unitInterval => clipped p.1 p.2) := by
    unfold clipped; fun_prop
  have joinCont : Continuous (fun p : unitInterval × unitInterval => joined p.1 p.2) := by
    unfold joined; fun_prop
  have allPairs : ∀ a b : unitInterval, (a, clipped a b, joined a b) ∈ closure realUnit.rationalSums := by
    intro a b
    refine dense.induction_on₂ (p := fun x y => (x, clipped x y, joined x y) ∈ closure realUnit.rationalSums) ?_ ?_ a b
    · exact isClosed_closure.preimage (continuous_fst.prodMk (clipCont.prodMk joinCont))
    · intro a b
      let v : RationalUnit := ⟨min b.val (1-a.val), le_min b.property.1 (sub_nonneg.mpr a.property.2),
        (min_le_left _ _).trans b.property.2⟩
      let w : RationalUnit := ⟨a.val + v.val, add_nonneg a.property.1 v.property.1,
        by have h := min_le_right b.val (1-a.val); change a.val + min b.val (1-a.val) ≤ 1; linarith⟩
      apply subset_closure
      refine ⟨a,v,w,rfl, ?_⟩
      have h1 : clipped (realUnit.mark a) (realUnit.mark b) = realUnit.mark v := by
        ext; change min (b.val : ℝ) (1-a.val) = ((min b.val (1-a.val) : ℚ) : ℝ)
        push_cast; rfl
      have h2 : joined (realUnit.mark a) (realUnit.mark b) = realUnit.mark w := by
        ext; change (a.val : ℝ) + (clipped _ _).val = ((a.val + v.val : ℚ) : ℝ)
        rw [h1, Rat.cast_add]; rfl
      rw [h1, h2]
  have hv : clipped x y = y := by
    ext; exact min_eq_left (by linarith [z.property.2] : y.val ≤ 1-x.val)
  have hw : joined x y = z := by ext; change x.val + (clipped x y).val = z.val; rw [hv, hs]
  simpa only [hv, hw] using allPairs x y

end RefinementGrid
end Foundation.Probability
