import Foundation.Probability
import Foundation.IntervalProduct
import Foundation.InformationCharacterization
import Foundation.MaxEnt

/-!
# The disjoint-sum law

The rational refinement marks name *equal parts*, not a numerical
assumption about the original scale. We build the scale from their cut.
Only the graph of the partial join is constrained.
-/
namespace Foundation.ProbabilityExtensions
open Set Foundation.Probability
open scoped unitInterval

private def zeroPart : RationalUnit := ⟨0, by constructor <;> norm_num⟩
private def onePart : RationalUnit := ⟨1, by constructor <;> norm_num⟩

/-- Partial disjoint union on the compact realised scale. The domain is
downward closed (reducing either part cannot destroy admissibility) and
closed (the limiting pair still counts). On rational refinements,
admissibility and addition are given by common subdivisions. No sum rule
is assumed at irrational pairs; the total representative outside the
domain is immaterial. -/
structure PartialJoin (G : RefinementGrid unitInterval) where
  domain : Set (unitInterval × unitInterval)
  closed : IsClosed domain
  down : ∀ {p q : unitInterval × unitInterval}, q ∈ domain → p ≤ q → p ∈ domain
  join : unitInterval → unitInterval → unitInterval
  cont : ContinuousOn (fun p : unitInterval × unitInterval => join p.1 p.2) domain
  rational_domain : ∀ a b : RationalUnit, (G.mark a, G.mark b) ∈ domain ↔ (a : ℚ) + b ≤ 1
  rational_join : ∀ a b c : RationalUnit, (a : ℚ) + b = c → join (G.mark a) (G.mark b) = G.mark c

namespace PartialJoin
variable {G : RefinementGrid unitInterval} (J : PartialJoin G)

/-- The cut from rational equal parts is an order isomorphism of the closed
scale. Its inverse transports the genuine additive graph back. -/
noncomputable def calibration (G : RefinementGrid unitInterval) : unitInterval ≃o unitInterval :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono G.unitCoordinate (fun _ _ h => G.strictMono_coordinate h))
    G.surjective_unitCoordinate

@[simp] theorem calibration_apply (x : unitInterval) :
    ((calibration G x : unitInterval) : ℝ) = G.coordinate x := rfl

theorem calibration_marks (q : RationalUnit) :
    calibration G (G.mark q) = RefinementGrid.realUnit.mark q := by
  apply Subtype.ext
  exact G.coordinate_mark q

def graph : Set (unitInterval × unitInterval × unitInterval) :=
  {t | (t.1, t.2.1) ∈ J.domain ∧ J.join t.1 t.2.1 = t.2.2}

theorem closed_graph : IsClosed J.graph := by
  let f (t : unitInterval × unitInterval × unitInterval) := (t.1, t.2.1)
  have hf : Continuous f := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hf' : ∀ x ∈ f ⁻¹' J.domain, f x ∈ J.domain := fun _ hx => hx
  let k (t : unitInterval × unitInterval × unitInterval) := (J.join t.1 t.2.1, t.2.2)
  have hk : ContinuousOn k (f ⁻¹' J.domain) :=
    (J.cont.comp hf.continuousOn hf').prodMk continuous_snd.snd.continuousOn
  have hdiag : IsClosed {p : unitInterval × unitInterval | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  exact hk.preimage_isClosed_of_isClosed (J.closed.preimage hf) hdiag

/-- If an admissible pair had regraded sum above one, there would already
be such a rational pair below it. This uses only downward closure. -/
theorem coordinates_sum_le {x y : unitInterval} (h : (x,y) ∈ J.domain) :
    G.coordinate x + G.coordinate y ≤ 1 := by
  by_contra! crossed
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show 1-G.coordinate y < G.coordinate x by linarith)
  have a0 : (0 : ℝ) ≤ a := (sub_nonneg.mpr (G.coordinate_mem y).2).trans ha.le
  have a1 : (a : ℝ) ≤ 1 := ha'.le.trans (G.coordinate_mem x).2
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show (1:ℝ)-a < G.coordinate y by linarith)
  have b0 : (0 : ℝ) ≤ b := (sub_nonneg.mpr a1).trans hb.le
  have b1 : (b : ℝ) ≤ 1 := hb'.le.trans (G.coordinate_mem y).2
  let r : RationalUnit := ⟨a, by exact_mod_cast And.intro a0 a1⟩
  let s : RationalUnit := ⟨b, by exact_mod_cast And.intro b0 b1⟩
  have hr : G.mark r ≤ x := G.strictMono_coordinate.le_iff_le.mp
    ((G.coordinate_mark r).trans_le ha'.le)
  have hs : G.mark s ≤ y := G.strictMono_coordinate.le_iff_le.mp
    ((G.coordinate_mark s).trans_le hb'.le)
  have hd : (a : ℚ) + b ≤ 1 := (J.rational_domain r s).mp (J.down h ⟨hr,hs⟩)
  have hd' : (a : ℝ) + b ≤ 1 := by exact_mod_cast hd
  linarith

/-- Transport the entire additive graph from the real interval, not just
sections of it. This proves the boundary pair with sum one as well. -/
theorem graph_of_coordinate_eq {x y z : unitInterval} (hs : G.coordinate z = G.coordinate x + G.coordinate y) :
    (x,y,z) ∈ J.graph := by
  let e := calibration G
  let f (t : unitInterval × unitInterval × unitInterval) :=
    (e.symm t.1, e.symm t.2.1, e.symm t.2.2)
  have ec := e.symm.continuous
  have hf : Continuous f := (ec.comp continuous_fst).prodMk
    ((ec.comp continuous_snd.fst).prodMk (ec.comp continuous_snd.snd))
  have sub : RefinementGrid.realUnit.rationalSums ⊆ f ⁻¹' J.graph := by
    rintro _ ⟨a,b,c,hc,rfl⟩
    have ha (q : RationalUnit) :
        e.symm (RefinementGrid.realUnit.mark q) = G.mark q := by
      rw [← calibration_marks (G := G) q]
      exact e.symm_apply_apply _
    change (e.symm _, e.symm _, e.symm _) ∈ J.graph
    simp only [ha]
    exact ⟨(J.rational_domain a b).mpr (by rw [hc]; exact c.property.2),
      J.rational_join a b c hc⟩
  have ht := RefinementGrid.realUnit_sum (x := e x) (y := e y) (z := e z) hs
  have hg := (J.closed_graph.preimage hf).closure_subset (closure_mono sub ht)
  simpa only [Set.mem_preimage, f, e.symm_apply_apply] using hg

/-- The full join graph and the additive graph coincide. In particular the
partial domain is the triangle *after* regraduation. -/
theorem graph_iff {x y z : unitInterval} :
    (x,y,z) ∈ J.graph ↔ G.coordinate z = G.coordinate x + G.coordinate y := by
  refine ⟨?_, J.graph_of_coordinate_eq⟩
  intro h
  have hs := J.coordinates_sum_le h.1
  let u : unitInterval := ⟨G.coordinate x + G.coordinate y,
    add_nonneg (G.coordinate_mem x).1 (G.coordinate_mem y).1, hs⟩
  let z' := (calibration G).symm u
  have hz : G.coordinate z' = G.coordinate x + G.coordinate y :=
    congrArg Subtype.val ((calibration G).apply_symm_apply u)
  have h' := J.graph_of_coordinate_eq hz
  exact congrArg G.coordinate (h.2.symm.trans h'.2) |>.trans hz

/-- A probability-calibrated mixture is allowed exactly up to total mass one. -/
theorem domain_iff {x y : unitInterval} :
    (x,y) ∈ J.domain ↔ G.coordinate x + G.coordinate y ≤ 1 := by
  refine ⟨J.coordinates_sum_le, fun hs => ?_⟩
  let u : unitInterval := ⟨G.coordinate x + G.coordinate y,
    add_nonneg (G.coordinate_mem x).1 (G.coordinate_mem y).1, hs⟩
  let z := (calibration G).symm u
  have hz : G.coordinate z = G.coordinate x + G.coordinate y :=
    congrArg Subtype.val ((calibration G).apply_symm_apply u)
  exact (J.graph_of_coordinate_eq hz).1


theorem joins_add {x y : unitInterval} (h : (x,y) ∈ J.domain) :
    G.coordinate (J.join x y) = G.coordinate x + G.coordinate y :=
  J.graph_iff.mp ⟨h,rfl⟩

/-- The two operations are not identified with one another: distributivity
tests how multiplying a permitted pair reads under the disjoint join. -/
def Distributive : Prop :=
  ∀ z x y : unitInterval, (x,y) ∈ J.domain →
    (z*x,z*y) ∈ J.domain ∧ z * J.join x y = J.join (z*x) (z*y)

theorem calibration_mul (hd : J.Distributive) (z x : unitInterval) :
    G.coordinate (z*x) = G.coordinate z * G.coordinate x := by
  let e := calibration G
  let F (s : ℝ) := G.coordinate (z * e.symm (projIcc (0 : ℝ) 1 zero_le_one s))
  have hmon : MonotoneOn F (Icc 0 1) := by
    intro a _ b _ hl
    apply G.monotone_coordinate
    apply (show Monotone (fun y : unitInterval => z * y) from fun y y' hy => by
      change z.val * y.val ≤ z.val * y'.val
      exact mul_le_mul_of_nonneg_left hy z.property.1)
    exact e.symm.monotone (monotone_projIcc zero_le_one hl)
  have hev (s : ℝ) (hs : s ∈ Icc 0 1) :
      G.coordinate (e.symm ⟨s,hs⟩) = s :=
    congrArg Subtype.val (e.apply_symm_apply ⟨s,hs⟩)
  have hF (s : ℝ) (hs : s ∈ Icc 0 1) :
      F s = G.coordinate (z * e.symm ⟨s,hs⟩) := by
    dsimp [F]
    rw [projIcc_of_mem _ hs]
  have hadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
      F (a+b) = F a + F b := by
    have ma : a ∈ Icc 0 1 := ⟨ha, by linarith⟩
    have mb : b ∈ Icc 0 1 := ⟨hb, by linarith⟩
    have mc : a+b ∈ Icc 0 1 := ⟨add_nonneg ha hb, hab⟩
    rw [hF _ ma,hF _ mb,hF _ mc]
    have hgraph : (e.symm ⟨a,ma⟩,e.symm ⟨b,mb⟩,e.symm ⟨a+b,mc⟩) ∈ J.graph :=
      J.graph_iff.mpr (by rw [hev,hev,hev])
    have hd' := hd z _ _ hgraph.1
    have hs : J.join (e.symm ⟨a,ma⟩) (e.symm ⟨b,mb⟩) = e.symm ⟨a+b,mc⟩ := hgraph.2
    have hw : z * J.join (e.symm ⟨a,ma⟩) (e.symm ⟨b,mb⟩) =
        J.join (z*e.symm ⟨a,ma⟩) (z*e.symm ⟨b,mb⟩) := hd'.2
    rw [← hs, hw, J.joins_add hd'.1]
  have hone : F 1 = G.coordinate z := by
    rw [hF 1 (by constructor <;> norm_num)]
    change G.coordinate (z * e.symm ⊤) = _
    rw [e.symm.map_top]
    change G.coordinate (z * 1) = _
    rw [mul_one]
  have hx : F (G.coordinate x) = G.coordinate (z*x) := by
    rw [hF _ (G.coordinate_mem x)]
    change G.coordinate (z * e.symm (e x)) = _
    rw [e.symm_apply_apply]
  rw [← hx, unit_cauchy hmon hadd (G.coordinate_mem x), hone]

/-- Lemma 9.6. Exact existence and uniqueness on the full domain, plus
the positive-power form if ordinary conjunction distributes. -/
theorem additive_representation (hd : J.Distributive) :
    ∃ m : ℝ, 0 < m ∧
      (∀ x : unitInterval, G.coordinate x = x.val ^ m) ∧
      (∀ x y : unitInterval, (x,y) ∈ J.domain →
        G.coordinate (J.join x y) = G.coordinate x + G.coordinate y) ∧
      ∀ k : unitInterval → ℝ, Continuous k → k 1 = 1 →
        (∀ x y : unitInterval, (x,y) ∈ J.domain → k (J.join x y) = k x + k y) →
        k = G.coordinate := by
  let h (x : ℝ) := G.coordinate (projIcc (0 : ℝ) 1 zero_le_one x)
  have hh (x : ℝ) (hx : x ∈ Icc 0 1) : h x = G.coordinate ⟨x,hx⟩ := by
    dsimp [h]; rw [projIcc_of_mem _ hx]
  have he0 : h 0 = 0 := by
    rw [hh 0 (by constructor <;> norm_num)]
    exact congrArg Subtype.val (calibration G).map_bot
  have he1 : h 1 = 1 := by
    rw [hh 1 (by constructor <;> norm_num)]
    exact congrArg Subtype.val (calibration G).map_top
  have hstrict : StrictMonoOn h (Icc 0 1) := by
    intro a ha b hb hab
    rw [hh a ha, hh b hb]
    exact G.strictMono_coordinate hab
  have hmul (a : ℝ) (ha : a ∈ Icc 0 1) (b : ℝ) (hb : b ∈ Icc 0 1) :
      h (a*b) = h a * h b := by
    rw [hh a ha, hh b hb, hh (a*b) (unitInterval.mul_mem ha hb)]
    exact J.calibration_mul hd ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨m,hm,hm'⟩ := multiplicative_calibration_is_power hstrict he0 he1 hmul
  refine ⟨m,hm,fun x => (hh x.val x.property).symm.trans (hm' x.val x.property), ?_, ?_⟩
  · exact fun _ _ => J.joins_add
  · intro k hk h1 ha
    apply G.unique_normalized_additive_coordinate hk
    · have he : G.mark onePart = (1 : unitInterval) := by
        apply (calibration G).injective
        rw [calibration_marks (G := G) onePart]
        have hone : RefinementGrid.realUnit.mark onePart = (⊤ : unitInterval) := by
          apply Subtype.ext
          change (((1 : ℚ) : ℝ)) = 1
          norm_num
        exact hone.trans ((calibration G).map_top).symm
      rwa [show (⟨1, _⟩ : RationalUnit) = onePart from rfl, he]
    · intro a b c hab
      rw [← J.rational_join a b c hab]
      exact ha _ _ ((J.rational_domain a b).mpr (by rw [hab]; exact c.property.2))

end PartialJoin

/-! ## From the calibrated join to Boolean/conditional probability -/

/-- Local data for the Boolean probability conclusion on the product scale.
The D2 operations are numerical only because the readout has the displayed
common scalar factorization. Ordinary refinement is required on positive
events only; at zero support the Boolean meet vanishes without an update. -/
structure ProductReadout {G : RefinementGrid unitInterval} (J : PartialJoin G)
    (E C : Type*) [BooleanAlgebra E] where
  read : C → E → unitInterval
  top : ∀ c, read c ⊤ = 1
  union : ∀ c a b, Disjoint a b → (read c a,read c b,read c (a ⊔ b)) ∈ J.graph
  after : ∀ c a, 0 < G.coordinate (read c a) → C
  meet : ∀ c a b h, read c (a ⊓ b) = read c a * read (after c a h) b
  mono : ∀ c, Monotone (read c)

namespace ProductReadout
variable {G : RefinementGrid unitInterval} {J : PartialJoin G}
  {E C : Type*} [BooleanAlgebra E] (B : ProductReadout J E C)

noncomputable def prob (c : C) (a : E) := G.coordinate (B.read c a)

theorem prob_top (c : C) : B.prob c ⊤ = 1 := by
  rw [prob, B.top]
  exact congrArg Subtype.val (PartialJoin.calibration G).map_top

theorem prob_union (c : C) (a b : E) :
    B.prob c (a ⊔ b) = B.prob c a + B.prob c b - B.prob c (a ⊓ b) := by
  have ha := J.graph_iff.mp (B.union c a (b \ a) disjoint_sdiff_self_right)
  have hb := J.graph_iff.mp (B.union c (b ⊓ a) (b \ a) disjoint_inf_sdiff)
  rw [sup_sdiff_self] at ha
  rw [sup_inf_sdiff, inf_comm] at hb
  unfold prob
  linarith

theorem prob_complement (c : C) (a : E) : B.prob c aᶜ = 1 - B.prob c a := by
  have ha : B.prob c (a ⊔ aᶜ) = B.prob c a + B.prob c aᶜ :=
    J.graph_iff.mp (B.union c a aᶜ disjoint_compl_right)
  rw [sup_compl_eq_top, B.prob_top] at ha
  linarith

theorem prob_product (hd : J.Distributive) (c : C) (a b : E) (h : 0 < B.prob c a) :
    B.prob c (a ⊓ b) = B.prob c a * B.prob (B.after c a h) b := by
  change G.coordinate (B.read c (a ⊓ b)) = _
  rw [B.meet c a b h]
  exact J.calibration_mul hd _ _

theorem null_joint (c : C) (a b : E) (h : B.prob c a = 0) :
    B.prob c (a ⊓ b) = 0 := by
  apply le_antisymm _ (G.coordinate_mem _).1
  exact (G.monotone_coordinate (B.mono c inf_le_left)).trans_eq h

end ProductReadout

/-- Dependence on a scalar statistic proves factorisation, not strict
increase. The ordered fields of the composed domain must carry that claim. -/
theorem monotone_faithful_inputs_can_coalesce :
    (∀ x y : ℝ, x ≤ y → min x 0 ≤ min y 0) ∧
    min (0 : ℝ) 0 = min 1 0 ∧ (0 : ℝ) < 1 := by
  exact ⟨fun _ _ h => min_le_min_right _ h, by norm_num, zero_lt_one⟩

/-! ## §10.2. What exact weighted accounting adds -/

open Foundation.Information

/-- Order-two Rényi moment on a positive-reference finite law. It has the
same scalar input as KL, with a different law for composing branches. -/
noncomputable def renyiMoment {ι : Type*} [Fintype ι] (q p : ι → ℝ) : ℝ :=
  ∑ i, q i ^ 2 / p i

theorem renyiMoment_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q p : ι → ℝ) (r s : κ → ℝ) :
    renyiMoment (fun a : ι × κ => q a.1 * r a.2) (fun a => p a.1 * s a.2) =
      renyiMoment q p * renyiMoment r s := by
  rw [renyiMoment, Fintype.sum_prod_type, renyiMoment, renyiMoment, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, mul_div_mul_comm]

theorem renyiMoment_weighted_identity {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hpos : ∀ i, 0 < p i) :
    renyiMoment q p = 1 + ∑ i, (q i - p i)^2 / p i := by
  have he (i) : q i ^ 2 / p i = (q i - p i)^2 / p i + (2*q i - p i) := by
    field_simp [(hpos i).ne']; ring
  simp only [renyiMoment, he, Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hp.2]
  ring

/-- Flat and hierarchical descriptions give exactly the same score.
The hierarchical combining law is *not* the arithmetic average of logs. -/
theorem renyiMoment_hierarchical {ι κ : Type} [Fintype ι] [Fintype κ]
    (q p : ι → ℝ) (r s : ι → κ → ℝ) :
    renyiMoment (joint q r) (joint p s) =
      ∑ i, (q i)^2 / p i * renyiMoment (r i) (s i) := by
  rw [renyiMoment, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [renyiMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [joint, joint, mul_pow, mul_div_mul_comm]

/-- Splitting each branch in the same way in both presentations need not
change the score. This includes symmetric equal-part refinements. -/
theorem renyiMoment_refine {ι κ : Type} [Fintype ι] [Fintype κ]
    (q p : ι → ℝ) (k : ι → κ → ℝ) (hk : ∀ i, IsLaw (k i)) :
    renyiMoment (joint q k) (joint p k) = renyiMoment q p := by
  rw [renyiMoment_hierarchical, renyiMoment]
  apply Finset.sum_congr rfl
  intro i _
  have he (j : κ) : (k i j)^2 / k i j = k i j := by
    by_cases z : k i j = 0
    · simp [z]
    · field_simp
  rw [renyiMoment]
  simp_rw [he]
  rw [(hk i).2, mul_one]

/-- Same typed probability data, small independent score law. Nonnegativity
and strictness hold throughout the normalised positive-reference scope. -/
theorem renyi2_nonneg_eq_zero {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hpos : ∀ i, 0 < p i) :
    0 ≤ Real.log (renyiMoment q p) ∧ (Real.log (renyiMoment q p) = 0 ↔ q = p) := by
  have hn (i : ι) : 0 ≤ (q i - p i)^2 / p i :=
    div_nonneg (sq_nonneg _) (hpos i).le
  have ht := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
  have hm : 1 ≤ renyiMoment q p := by
    rw [renyiMoment_weighted_identity hq hp hpos]
    linarith
  have hmp : 0 < renyiMoment q p := zero_lt_one.trans_le hm
  refine ⟨Real.log_nonneg hm, ?_⟩
  have elim : Real.log (renyiMoment q p) = 0 ↔ renyiMoment q p = 1 := by
    rw [← Real.log_one]
    exact Real.log_injOn_pos.eq_iff (show renyiMoment q p ∈ Ioi 0 from hmp)
      (show (1:ℝ) ∈ Ioi 0 from by norm_num)
  rw [elim, renyiMoment_weighted_identity hq hp hpos]
  constructor
  · intro he
    have hz : ∑ i, (q i - p i)^2 / p i = 0 := by linarith
    funext i
    have hv : (q i - p i)^2 / p i = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hn).mp hz) i
    have hsq := (div_eq_zero_iff.mp hv).resolve_right (hpos i).ne'
    nlinarith
  · rintro rfl
    simp

/-- Both marginals are uniform. The rows under the new state are one
uniform row and one (1/4,3/4) row, with a uniform reference in both.
The joint moment is 9/8; weighting the *log* row scores would force
its square to be 5/4, which is false. -/
theorem renyi_not_weighted_accounting :
    let p : Bool → ℝ := fun _ => 1/2
    let r (x : Bool) : Bool → ℝ := if x then binary (1/4) else p
    let s : Bool → Bool → ℝ := fun _ => p
    Real.log (renyiMoment (joint p r) (joint p s)) ≠
      Real.log (renyiMoment p p) + ∑ x, p x * Real.log (renyiMoment (r x) (s x)) := by
  dsimp only
  rw [show renyiMoment (joint (fun (_ : Bool) => 1/2)
      (fun (x : Bool) => if x then binary (1/4) else fun _ => 1/2))
      (joint (fun (_ : Bool) => 1/2) (fun (_ _ : Bool) => 1/2)) = 9/8 by
    norm_num [renyiMoment, Fintype.sum_prod_type, Fintype.sum_bool, joint, binary]]
  simp only [Fintype.sum_bool]
  norm_num [renyiMoment, Fintype.sum_bool, binary]
  intro h
  have he : 2 * Real.log (9/8) = Real.log (5/4) := by linarith
  have hs : (9/8 : ℝ) * (9/8) = 5/4 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 9/8), ← Real.exp_add, ← two_mul, he, Real.exp_log (by norm_num)]
  norm_num at hs

/-! ## §§11.1–11.2. The complete least-departure question -/

open Foundation.Information (completions priorAnswer kl Dominated)

/-- A feasible supported state survives exactly when no supported feasible
competitor has strictly less classified departure. This is an answer to the
*minimum-departure* question, not a consequence of having named a reference
without asking that question. -/
theorem completion_iff_no_cheaper {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (C : Set (ι → ℝ)) (x : ι → ℝ) :
    x ∈ completions m C ↔
      x ∈ C ∧ Dominated x m ∧ ¬ ∃ y ∈ C, Dominated y m ∧ kl y m < kl x m := by
  change ((x ∈ C ∧ Dominated x m) ∧
    ∀ y ∈ C ∩ {q | Dominated q m}, kl x m ≤ kl y m) ↔ _
  constructor
  · rintro ⟨⟨hx,hs⟩, h⟩
    exact ⟨hx,hs,fun ⟨y,hy,ht,he⟩ => (not_lt_of_ge (h y ⟨hy,ht⟩)) he⟩
  · rintro ⟨hx,hs,h⟩
    exact ⟨⟨hx,hs⟩, fun y ⟨hy,ht⟩ => not_lt.mp (fun he => h ⟨y,hy,ht,he⟩)⟩

/-- Missing attainment has a useful exact certificate: every supported
feasible candidate has a strictly cheaper supported feasible counterpart.
If there are no supported candidates, the certificate is vacuous and that
case can separately be named as infeasibility. -/
theorem no_attainment_iff {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (C : Set (ι → ℝ)) :
    completions m C = ∅ ↔
      ∀ x ∈ C, Dominated x m → ∃ y ∈ C, Dominated y m ∧ kl y m < kl x m := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  simp_rw [completion_iff_no_cheaper]
  constructor
  · intro h x hx hd
    by_contra hn
    exact h x ⟨hx,hd,hn⟩
  · intro h x hx
    exact hx.2.2 (h x hx.1 hx.2.1)

/-- The reference labels can change, without selecting a reference.
The same relabelling must transport the cost comparison and the feasible
relation. Both attained pairs and nonattainment certificates transport. -/
theorem prior_report_map {R R' X X' : Type*}
    (e : R ≃ R') (f : X ≃ X') (R₀ : Set R) (C : Set X)
    (g : R → X → ℝ) (g' : R' → X' → ℝ)
    (order : ∀ r x y, g r x ≤ g r y ↔ g' (e r) (f x) ≤ g' (e r) (f y)) :
    let opt (r : R) := minimizers (g r) C
    let opt' (r : R') := minimizers (g' r) (f '' C)
    (e.prodCongr f) '' {p : R × X | p.1 ∈ R₀ ∧ p.2 ∈ opt p.1} =
      {p : R' × X' | p.1 ∈ e '' R₀ ∧ p.2 ∈ opt' p.1} ∧
    e '' {r | r ∈ R₀ ∧ opt r = ∅} =
      {r | r ∈ e '' R₀ ∧ opt' r = ∅} := by
  dsimp only
  have transport (r : R) :
      f '' minimizers (g r) C = minimizers (g' (e r)) (f '' C) := by
    ext u
    obtain ⟨x,rfl⟩ := f.surjective u
    rw [f.injective.mem_set_image]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨⟨x,hx,rfl⟩, ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (order r x y).mp (h y hy)
    · rintro ⟨hm,h⟩
      refine ⟨f.injective.mem_set_image.mp hm,fun y hy => ?_⟩
      exact (order r x y).mpr (h (f y) ⟨y,hy,rfl⟩)
  constructor
  · ext ⟨r,x⟩
    obtain ⟨t,rfl⟩ := e.surjective r
    obtain ⟨y,rfl⟩ := f.surjective x
    change (e.prodCongr f) (t,y) ∈ _ ↔ _
    rw [(e.prodCongr f).injective.mem_set_image]
    change t ∈ R₀ ∧ y ∈ _ ↔ e t ∈ e '' R₀ ∧ f y ∈ _
    rw [e.injective.mem_set_image, ← transport t, f.injective.mem_set_image]
  · ext r
    obtain ⟨t,rfl⟩ := e.surjective r
    rw [e.injective.mem_set_image]
    change t ∈ R₀ ∧ minimizers (g t) C = ∅ ↔
      e t ∈ e '' R₀ ∧ minimizers (g' (e t)) (f '' C) = ∅
    rw [e.injective.mem_set_image, ← transport t, Set.image_eq_empty]

/-- Both slots matter: a prior report has just one attained case and no
other unresolved reference exactly when it has one permitted reference
and just one attained completion. -/
theorem prior_point_iff {ι R : Type*} [Fintype ι] (allowed : Set R)
    (ref : R → ι → ℝ) (C : Set (ι → ℝ)) (r : R) (x : ι → ℝ) :
    priorAnswer allowed ref C = ({(r,x)}, ∅) ↔
      allowed = {r} ∧ completions (ref r) C = {x} := by
  constructor
  · intro he
    have hatt := congrArg Prod.fst he
    have hno := congrArg Prod.snd he
    change {a : R × (ι → ℝ) | a.1 ∈ allowed ∧ a.2 ∈ completions (ref a.1) C} = {(r,x)} at hatt
    change {t | t ∈ allowed ∧ completions (ref t) C = ∅} = ∅ at hno
    have hr : r ∈ allowed ∧ x ∈ completions (ref r) C :=
      hatt.ge (by simp : (r,x) ∈ ({(r,x)} : Set (R × (ι → ℝ))))
    refine ⟨?_, ?_⟩
    · ext t
      constructor
      · intro ht
        have hn : (completions (ref t) C).Nonempty := by
          by_contra! bad
          exact (hno.le (show t ∈ {u | u ∈ allowed ∧ completions (ref u) C = ∅} from ⟨ht,bad⟩)).elim
        obtain ⟨y,hy⟩ := hn
        have ha : (t,y) = (r,x) :=
          hatt.le (show (t,y) ∈ {a : R × (ι → ℝ) | a.1 ∈ allowed ∧ a.2 ∈ completions (ref a.1) C} from ⟨ht,hy⟩)
        exact congrArg Prod.fst ha
      · rintro (rfl : t = r)
        exact hr.1
    · ext y
      constructor
      · intro hy
        have ha : (r,y) = (r,x) :=
          hatt.le (show (r,y) ∈ {a : R × (ι → ℝ) | a.1 ∈ allowed ∧ a.2 ∈ completions (ref a.1) C} from ⟨hr.1,hy⟩)
        exact congrArg Prod.snd ha
      · rintro (rfl : y = x)
        exact hr.2
  · rintro ⟨rfl, h⟩
    apply Prod.ext
    · ext ⟨t,y⟩
      by_cases he : t = r <;> simp [priorAnswer, he, h, Prod.mk.injEq]
    · ext t
      by_cases he : t = r <;> simp [priorAnswer, he, h]

#print axioms renyiMoment_hierarchical
#print axioms renyiMoment_refine
#print axioms renyi2_nonneg_eq_zero
#print axioms prior_point_iff
#print axioms ProductReadout.prob_union
#print axioms ProductReadout.prob_complement
#print axioms ProductReadout.prob_product
#print axioms ProductReadout.null_joint
#print axioms monotone_faithful_inputs_can_coalesce
#print axioms renyiMoment_product
#print axioms renyiMoment_weighted_identity
#print axioms renyi_not_weighted_accounting
#print axioms completion_iff_no_cheaper
#print axioms no_attainment_iff
#print axioms prior_report_map

#print axioms PartialJoin.graph_iff
#print axioms PartialJoin.domain_iff
#print axioms PartialJoin.calibration_mul
#print axioms PartialJoin.additive_representation

end Foundation.ProbabilityExtensions
