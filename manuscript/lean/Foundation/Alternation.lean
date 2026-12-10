import Foundation.ProjectionGeometry
import Foundation.KLEnvelope

/-! Alternating forward KL projections onto two finite affine moment families. -/
noncomputable section
namespace Foundation.Information
open Filter
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι]

/-- A positive feasible competitor ensures that the unique finite moment projection
has full support. Positivity of later iterates is proved from this common witness. -/
private theorem projection_positive {J : Type*} {f : J → ι → ℝ} {c : J → ℝ} {p r a : ι → ℝ}
    (hp : ∀ i, 0 < p i) (ha : a ∈ momentFamily f c) (haPos : ∀ i, 0 < a i)
    (hr : r ∈ minimizers (fun q => updateCost q p) (momentFamily f c)) : ∀ i, 0 < r i := by
  have hdom (q : ι → ℝ) : Dominated q p := fun i _ => (hp i).ne'
  have hmin : IsMinOn (facePotential p) (momentFamily f c) r := by
    apply isMinOn_iff.mpr
    intro y hy
    have hle : updateCost r p ≤ updateCost y p := hr.2 y hy
    rwa [updateCost_finite (hdom r), updateCost_finite (hdom y), kl_eq_facePotential (hdom r),
      kl_eq_facePotential (hdom y), WithTop.coe_le_coe] at hle
  have hs := dominated_by_face_minimizer (convex_momentFamily f c) (fun z hz => hz.1.1) hr.1 hmin ha
  exact fun i => lt_of_le_of_ne (hr.1.1.1 i) (Ne.symm (hs i (haPos i).ne'))

/-- x is the state before the first projection in a cycle and y is the state
between the two projections. Membership in the argmin records the entire update rule. -/
structure AlternatingRun (C D : Set (ι → ℝ)) (p : ι → ℝ) where
  x : ℕ → ι → ℝ
  y : ℕ → ι → ℝ
  start : x 0 = p
  firstStep : ∀ n, y n ∈ minimizers (fun q => updateCost q (x n)) C
  secondStep : ∀ n, x (n+1) ∈ minimizers (fun q => updateCost q (y n)) D

private abbrev PositiveLaw (ι : Type*) [Fintype ι] := {q : ι → ℝ // IsLaw q ∧ ∀ i, 0 < q i}

private theorem positive_step_exists {J : Type*} {f : J → ι → ℝ} {c : J → ℝ} {a : ι → ℝ}
    (ha : a ∈ momentFamily f c) (hpos : ∀ i, 0 < a i) (p : PositiveLaw ι) :
    ∃ r : PositiveLaw ι, r.val ∈ minimizers (fun q => updateCost q p.val) (momentFamily f c) := by
  obtain ⟨r, hr, _⟩ := moment_projection_existsUnique p.2.1 p.2.2 ⟨a,ha⟩
  exact ⟨⟨r, hr.1.1, projection_positive p.2.2 ha hpos hr⟩,hr⟩

variable {J K : Type*} {f : J → ι → ℝ} {g : K → ι → ℝ} {b : J → ℝ} {c : K → ℝ}
    {p a : ι → ℝ}

theorem alternating_run_exists (hp : IsLaw p) (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i) :
    Nonempty (AlternatingRun (momentFamily f b) (momentFamily g c) p) := by
  classical
  let first (v : PositiveLaw ι) := (positive_step_exists ha.1 hapos v).choose
  let second (v : PositiveLaw ι) := (positive_step_exists ha.2 hapos v).choose
  let x : ℕ → PositiveLaw ι := Nat.rec ⟨p,hp,hpos⟩ (fun _ z => second (first z))
  exact ⟨⟨fun n => (x n).val, fun n => (first (x n)).val, rfl,
    fun n => (positive_step_exists ha.1 hapos (x n)).choose_spec,
    fun n => (positive_step_exists ha.2 hapos (first (x n))).choose_spec⟩⟩

namespace AlternatingRun

variable (s : AlternatingRun (momentFamily f b) (momentFamily g c) p)

private theorem x_law (hp : IsLaw p) : ∀ n, IsLaw (s.x n)
  | 0 => by rw [s.start]; exact hp
  | n + 1 => (s.secondStep n).1.1

private theorem iterates_positive (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i) :
    ∀ n, (∀ i, 0 < s.x n i) ∧ (∀ i, 0 < s.y n i) := by
  have nextY n (h : ∀ i, 0 < s.x n i) := projection_positive h ha.1 hapos (s.firstStep n)
  intro n
  induction n with
  | zero =>
    have h : ∀ i, 0 < s.x 0 i := by rw [s.start]; exact hpos
    exact ⟨h,nextY 0 h⟩
  | succ n ih =>
    have h := projection_positive ih.2 ha.2 hapos (s.secondStep n)
    exact ⟨h, nextY (n+1) h⟩

/-- Conservation through a complete cycle for *every* common feasible law. -/
theorem cycle_identity (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i)
    {r : ι → ℝ} (hr : r ∈ momentFamily f b ∩ momentFamily g c) (n : ℕ) :
    kl r (s.x n) = kl r (s.x (n+1)) + kl (s.x (n+1)) (s.y n) + kl (s.y n) (s.x n) := by
  obtain ⟨hx,hy⟩ := s.iterates_positive hpos ha hapos n
  rw [kl_pythagorean_moment_projection hx (s.firstStep n) hr.1,
      kl_pythagorean_moment_projection hy (s.secondStep n) hr.2]

/-- Cancelling the accumulated step costs leaves the same difference for
any two common feasible laws, independently of the cycle index. -/
theorem cumulative_identity (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i)
    {r : ι → ℝ} (hr : r ∈ momentFamily f b ∩ momentFamily g c) (n : ℕ) :
    kl r p - kl r (s.x n) = kl a p - kl a (s.x n) := by
  induction n with
  | zero => simp [s.start]
  | succ n ih =>
    linarith only [ih,s.cycle_identity hpos ha hapos ha n,s.cycle_identity hpos ha hapos hr n]

end AlternatingRun

/-- Finite reverse-KL sublevel sets based at a positive law avoid the boundary.
The envelope excludes a zero limit coordinate along any sequence in the sublevel set. -/
private theorem positive_limit_of_bounded {u v : ι → ℝ} {P : ℕ → ι → ℝ} {B : ℝ}
    (hu : IsLaw u) (huPos : ∀ i, 0 < u i) (hv : IsLaw v)
    (hP : ∀ n, IsLaw (P n)) (hPPos : ∀ n i, 0 < P n i)
    (hbound : ∀ n, kl u (P n) ≤ B) (hlim : Tendsto P atTop (𝓝 v)) : ∀ i, 0 < v i := by
  have hs : Dominated u v := by
    by_contra h
    have ht := kl_envelope_infinite hu hv h (Q := fun _ => u) (fun _ => hu) hP
      (fun n i _ => (hPPos n i).ne') (fun _ => tendsto_const_nhds) (tendsto_pi_nhds.mp hlim)
    obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop B).exists
    exact hn.not_ge (hbound n)
  intro i
  exact lt_of_le_of_ne (hv.1 i) (Ne.symm (hs i (huPos i).ne'))

/-- Numerators may have zeros. Positivity on the reference side makes the
directed divergence continuous along the indicated sequences. -/
private theorem kl_limit {u v : ι → ℝ} {U V : ℕ → ι → ℝ}
    (hpos : ∀ i, 0 < v i) (hV : ∀ n i, 0 < V n i)
    (cu : Tendsto U atTop (𝓝 u)) (cv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => kl (U n) (V n)) atTop (𝓝 (kl u v)) := by
  have hd n : Dominated (U n) (V n) := fun i _ => (hV n i).ne'
  have hdu : Dominated u v := fun i _ => (hpos i).ne'
  simp_rw [kl_eq_log_difference (hd _), kl_eq_log_difference hdu]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h := tendsto_pi_nhds.mp cu i
  exact (Real.continuous_mul_log.continuousAt.tendsto.comp h).sub
    (h.mul ((Real.continuousAt_log (hpos i).ne').tendsto.comp (tendsto_pi_nhds.mp cv i)))

namespace AlternatingRun
variable (s : AlternatingRun (momentFamily f b) (momentFamily g c) p)

private theorem bounds_and_decay (hp : IsLaw p) (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i) :
    (∀ n, kl a (s.x n) ≤ kl a p ∧ kl a (s.y n) ≤ kl a p) ∧
    Tendsto (fun n => kl (s.x (n+1)) (s.y n)) atTop (𝓝 0) := by
  let d (n : ℕ) := kl a (s.x n)
  have pos := s.iterates_positive hpos ha hapos
  have hx (n : ℕ) := kl_nonneg ((s.firstStep n).1.1) (s.x_law hp n) (fun i _ => ((pos n).1 i).ne')
  have hy (n : ℕ) := kl_nonneg ((s.secondStep n).1.1) ((s.firstStep n).1.1)
      (fun i _ => ((pos n).2 i).ne')
  have ha0 (n : ℕ) := kl_nonneg ha.1.1 (s.x_law hp n) (fun i _ => ((pos n).1 i).ne')
  have hcycle := s.cycle_identity hpos ha hapos ha
  have hm : Antitone d := antitone_nat_of_succ_le fun n => by
    dsimp [d]
    linarith only [hcycle n, hx n, hy n]
  have upper n : d n ≤ kl a p := by simpa [d,s.start] using hm (Nat.zero_le n)
  constructor
  · intro n
    refine ⟨upper n, ?_⟩
    have hh := kl_pythagorean_moment_projection (pos n).1 (s.firstStep n) ha.1
    have hu : kl a (s.x n) ≤ kl a p := upper n
    linarith only [hh,hx n,hu]
  · have hlim := tendsto_atTop_ciInf hm (show BddBelow (Set.range d) from ⟨0,fun _ ⟨n,h⟩ => h ▸ ha0 n⟩)
    apply squeeze_zero hy (g := fun n => d n - d (n+1))
    · intro n
      dsimp [d]
      linarith only [hcycle n,hx n]
    · simpa [Function.comp_def] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))

/-- The pair of half-iterates in each cycle converges to the common reference projection. -/
theorem tends_to_projection (hp : IsLaw p) (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i)
    {r : ι → ℝ} (hr : r ∈ minimizers (fun q => updateCost q p) (momentFamily f b ∩ momentFamily g c)) :
    Tendsto (fun n => (s.x (n+1),s.y n)) atTop (𝓝 (r,r)) := by
  classical
  let pair := fun n => (s.x (n+1),s.y n)
  have hbox {v : ι → ℝ} (hv : IsLaw v) : v ∈ Set.Icc (0 : ι → ℝ) 1 := by
    refine ⟨hv.1,fun i => ?_⟩
    change v i ≤ 1
    exact hv.2 ▸ Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)
  have compact := isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)
  obtain ⟨bound,decay⟩ := s.bounds_and_decay hp hpos ha hapos
  have positive := s.iterates_positive hpos ha hapos
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨⟨x,y⟩, _, ms, hms, lim⟩ := (compact.prod compact).tendsto_subseq
    (x := pair ∘ ns) (fun n => ⟨hbox ((s.secondStep _).1.1), hbox ((s.firstStep _).1.1)⟩)
  let m := ns ∘ ms
  have hm : Tendsto m atTop atTop := hns.comp hms.tendsto_atTop
  have hxlim : Tendsto (fun n => s.x (m n + 1)) atTop (𝓝 x) := ((Prod.tendsto_iff _ _).mp lim).1
  have hylim : Tendsto (fun n => s.y (m n)) atTop (𝓝 y) := ((Prod.tendsto_iff _ _).mp lim).2
  have hx : x ∈ momentFamily g c := (isClosed_momentFamily _ _).mem_of_tendsto hxlim
    (Eventually.of_forall fun n => (s.secondStep (m n)).1)
  have hy : y ∈ momentFamily f b := (isClosed_momentFamily _ _).mem_of_tendsto hylim
    (Eventually.of_forall fun n => (s.firstStep (m n)).1)
  have xpos := positive_limit_of_bounded ha.1.1 hapos hx.1 (fun n => (s.secondStep (m n)).1.1)
    (fun n => (positive (m n + 1)).1) (fun n => (bound (m n + 1)).1) hxlim
  have ypos := positive_limit_of_bounded ha.1.1 hapos hy.1 (fun n => (s.firstStep (m n)).1.1)
    (fun n => (positive (m n)).2) (fun n => (bound (m n)).2) hylim
  have hxy0 : kl x y = 0 := tendsto_nhds_unique
    (kl_limit ypos (fun n => (positive (m n)).2) hxlim hylim) (decay.comp hm)
  have hxy := (kl_eq_zero_iff hx.1 hy.1 (fun i _ => (ypos i).ne')).mp hxy0
  subst y
  have hcompare {z : ι → ℝ} (hz : z ∈ momentFamily f b ∩ momentFamily g c) :
      kl z p - kl z x = kl a p - kl a x := by
    have hleft := (kl_limit xpos (fun n => (positive (m n + 1)).1)
      (show Tendsto (fun _ : ℕ => z) atTop (𝓝 z) from tendsto_const_nhds) hxlim).const_sub (kl z p)
    have hright := (kl_limit xpos (fun n => (positive (m n + 1)).1)
      (show Tendsto (fun _ : ℕ => a) atTop (𝓝 a) from tendsto_const_nhds) hxlim).const_sub (kl a p)
    exact tendsto_nhds_unique_of_eventuallyEq hleft hright <|
      Eventually.of_forall fun n => s.cumulative_identity hpos ha hapos hz (m n+1)
  have hbase := hcompare (z := x) ⟨hy,hx⟩
  rw [kl_self,sub_zero] at hbase
  have hmin : x ∈ minimizers (fun q => updateCost q p) (momentFamily f b ∩ momentFamily g c) := by
    refine ⟨⟨hy,hx⟩,fun z hz => ?_⟩
    change updateCost x p ≤ updateCost z p
    rw [updateCost_finite (fun i _ => (hpos i).ne'), updateCost_finite (fun i _ => (hpos i).ne'),
      WithTop.coe_le_coe]
    linarith only [hcompare hz,hbase,kl_nonneg hz.1.1 hx.1 (fun i _ => (xpos i).ne')]
  obtain ⟨_, _, only⟩ := existsUnique_kl_projection hp (fun z (hz : z ∈ momentFamily f b ∩ momentFamily g c) => hz.1.1)
    ((isClosed_momentFamily _ _).inter (isClosed_momentFamily _ _))
    ((convex_momentFamily _ _).inter (convex_momentFamily _ _)) ⟨a,ha,fun i _ => (hpos i).ne'⟩
  have hxr := (only x hmin).trans (only r hr).symm
  subst x
  exact ⟨ms,hxlim.prodMk_nhds hylim⟩

end AlternatingRun

/-- Paper Corollary 12.8 and the alternating clause of Theorem 12.9. A common
positive feasible law ensures the iteration exists. Every alternating sequence
of exact projections has the same limit, the original-prior joint projection. -/
theorem alternating_moment_projections (hp : IsLaw p) (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i) :
    Nonempty (AlternatingRun (momentFamily f b) (momentFamily g c) p) ∧
    ∃! r, r ∈ minimizers (fun q => updateCost q p) (momentFamily f b ∩ momentFamily g c) ∧
      ∀ s : AlternatingRun (momentFamily f b) (momentFamily g c) p,
        Tendsto s.x atTop (𝓝 r) ∧ Tendsto s.y atTop (𝓝 r) := by
  obtain ⟨r,hr,only⟩ := existsUnique_kl_projection hp
    (fun z (hz : z ∈ momentFamily f b ∩ momentFamily g c) => hz.1.1)
    ((isClosed_momentFamily _ _).inter (isClosed_momentFamily _ _))
    ((convex_momentFamily _ _).inter (convex_momentFamily _ _)) ⟨a,ha,fun i _ => (hpos i).ne'⟩
  refine ⟨alternating_run_exists hp hpos ha hapos, r, ⟨hr,fun s => ?_⟩,fun z hz => only z hz.1⟩
  obtain ⟨hx,hy⟩ := (Prod.tendsto_iff _ _).mp (s.tends_to_projection hp hpos ha hapos hr)
  exact ⟨(tendsto_add_atTop_iff_nat 1).mp hx, hy⟩

end Foundation.Information
