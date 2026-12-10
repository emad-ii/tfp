import Foundation.Updating
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Support of a finite KL projection and the affine Pythagorean theorem. -/
noncomputable section
namespace Foundation.Information
open scoped Topology BigOperators
open Filter
variable {ι : Type*} [Fintype ι]

/-- A finite KL minimizer has the entire attainable support. Mixing in a
missing positive coordinate contributes a term proportional to t log t. -/
theorem dominated_by_face_minimizer {p r q : ι → ℝ} {C : Set (ι → ℝ)}
    (hconv : Convex ℝ C) (hn : ∀ z ∈ C, ∀ i, 0 ≤ z i)
    (hr : r ∈ C) (hmin : IsMinOn (facePotential p) C r) (hq : q ∈ C) :
    Dominated q r := by
  classical
  intro j hqj hrj
  have hj : 0 < q j := lt_of_le_of_ne (hn q hq j) (Ne.symm hqj)
  let d := (facePotential p r - facePotential p q) / q j
  let u := min 0 d - 1
  have hu0 : u < 0 := by dsimp [u]; linarith [min_le_left (0 : ℝ) d]
  have hud : u < d := by dsimp [u]; linarith [min_le_right (0 : ℝ) d]
  let t := Real.exp u
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr hu0
  have hcut : u * q j < facePotential p r - facePotential p q := (lt_div_iff₀ hj).mp hud
  let term (i : ι) (x : ℝ) := x * Real.log x - x * Real.log (p i)
  let z := (1-t) • r + t • q
  have hz : z ∈ C := hconv hr hq (sub_nonneg.mpr ht1.le) ht.le (by ring)
  have hcoord (i : ι) : term i (z i) ≤ (1-t) * term i (r i) + t * term i (q i) +
      (if i = j then t * (q j * u) else 0) := by
    change term i ((1-t) * r i + t * q i) ≤ _
    by_cases hij : i = j
    · subst i
      simp only [term, hrj, mul_zero, zero_add, zero_mul, sub_self, ite_true]
      rw [Real.log_mul ht.ne' hqj, show Real.log t = u from Real.log_exp u]
      ring_nf
      exact le_rfl
    · have h := Real.convexOn_mul_log.2 (hn r hr i) (hn q hq i)
        (sub_nonneg.mpr ht1.le) ht.le (show 1-t+t=1 by ring)
      simp only [smul_eq_mul] at h
      simp only [term, hij, ite_false, add_zero]
      linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hsum
  change facePotential p z ≤ (1-t) * facePotential p r + t * facePotential p q + t * (q j * u)
    at hsum
  have hlow : facePotential p r ≤ facePotential p z := hmin hz
  have hneg : facePotential p q - facePotential p r + q j * u < 0 := by linarith
  have := mul_neg_of_pos_of_neg ht hneg
  linarith only [this, hsum, hlow]

/-- Moment equalities specify the affine part; normalization and nonnegativity
specify the simplex. The number of declared moment tests need not be finite. -/
def momentFamily {J : Type*} (f : J → ι → ℝ) (c : J → ℝ) : Set (ι → ℝ) :=
  {q | IsLaw q ∧ ∀ j, ∑ i, q i * f j i = c j}

private theorem affine_isLaw {r q : ι → ℝ} (hr : IsLaw r) (hq : IsLaw q)
    (t : ℝ) (hn : ∀ i, 0 ≤ r i + t * (q i - r i)) :
    IsLaw (fun i => r i + t * (q i - r i)) := by
  refine ⟨hn, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hq.2, hr.2]
  ring

private theorem affine_mem {J : Type*} {f : J → ι → ℝ} {c : J → ℝ}
    {r q : ι → ℝ} (hr : r ∈ momentFamily f c) (hq : q ∈ momentFamily f c)
    (t : ℝ) (hn : ∀ i, 0 ≤ r i + t * (q i - r i)) :
    (fun i => r i + t * (q i - r i)) ∈ momentFamily f c := by
  refine ⟨affine_isLaw hr.1 hq.1 t hn, fun j => ?_⟩
  simp only [add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hq.2 j, hr.2 j, sub_self, mul_zero, add_zero]

theorem convex_momentFamily {J : Type*} (f : J → ι → ℝ) (c : J → ℝ) :
    Convex ℝ (momentFamily f c) := by
  intro r hr q hq a b ha hb hab
  have h (i : ι) : a * r i + b * q i = r i + b * (q i - r i) := by
    rw [show a = 1-b by linarith]
    ring
  have heq : a • r + b • q = (fun i => r i + b * (q i - r i)) := funext h
  rw [heq]
  exact affine_mem hr hq b fun i => (h i) ▸ add_nonneg (mul_nonneg ha (hr.1.1 i))
    (mul_nonneg hb (hq.1.1 i))

theorem isClosed_momentFamily {J : Type*} (f : J → ι → ℝ) (c : J → ℝ) :
    IsClosed (momentFamily f c) := by
  have heq : momentFamily f c = ((⋂ i, {q : ι → ℝ | 0 ≤ q i}) ∩ {q | (∑ i, q i) = 1}) ∩
      (⋂ j, {q | ∑ i, q i * f j i = c j}) := by
    ext q
    simp [momentFamily, IsLaw]
  rw [heq]
  apply IsClosed.inter
  · exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const

/-- A nonempty moment family and a positive prior have a unique KL projection. -/
theorem moment_projection_existsUnique {J : Type*} {f : J → ι → ℝ} {c : J → ℝ}
    {p : ι → ℝ} (hp : IsLaw p) (hpos : ∀ i, 0 < p i) (hne : (momentFamily f c).Nonempty) :
    ∃! r, r ∈ minimizers (fun x => updateCost x p) (momentFamily f c) := by
  obtain ⟨q, hq⟩ := hne
  exact existsUnique_kl_projection hp (fun _ h => h.1) (isClosed_momentFamily f c)
    (convex_momentFamily f c) ⟨q, hq, fun i _ => (hpos i).ne'⟩

private theorem minOn_of_positive_prior {p r : ι → ℝ} {C : Set (ι → ℝ)}
    (hp : ∀ i, 0 < p i) (hr : r ∈ minimizers (fun x => updateCost x p) C) :
    IsMinOn (facePotential p) C r := by
  have hdom (x : ι → ℝ) : Dominated x p := fun i _ => (hp i).ne'
  apply isMinOn_iff.mpr
  intro y hy
  have hle : updateCost r p ≤ updateCost y p := hr.2 y hy
  rwa [updateCost_finite (hdom r), updateCost_finite (hdom y), kl_eq_facePotential (hdom r),
    kl_eq_facePotential (hdom y), WithTop.coe_le_coe] at hle

/-- Pythagorean equality for a finite moment family. With a strictly positive
reference, even a boundary minimizer suffices: on coordinates where it vanishes
every feasible law vanishes. Thus the two-sided feasible variation can be taken
on the actual support. -/
theorem kl_pythagorean_moment_projection {J : Type*} {f : J → ι → ℝ} {c : J → ℝ}
    {q r p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hr : r ∈ minimizers (fun x => updateCost x p) (momentFamily f c))
    (hq : q ∈ momentFamily f c) :
    kl q p = kl q r + kl r p := by
  have hdom (x : ι → ℝ) : Dominated x p := fun i _ => (hp i).ne'
  have hmin := minOn_of_positive_prior hp hr
  have hd := dominated_by_face_minimizer (convex_momentFamily f c) (fun z hz => hz.1.1) hr.1 hmin hq
  let v := fun i => q i - r i
  let z := fun (t : ℝ) i => r i + t * v i
  have heventually : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 ≤ z t i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : r i = 0
    · have hqi : q i = 0 := by_contra fun h => hd i h hi
      exact Filter.Eventually.of_forall fun t => by simp [z, v, hi, hqi]
    · have hpos : 0 < z 0 i := by simpa [z] using lt_of_le_of_ne (hr.1.1.1 i) (Ne.symm hi)
      have hc : ContinuousAt (fun t => z t i) 0 := by dsimp [z]; fun_prop
      exact (hc.tendsto.eventually (eventually_gt_nhds hpos)).mono fun _ h => h.le
  have hlocal : IsLocalMin (fun t => facePotential p (z t)) (0 : ℝ) := by
    filter_upwards [heventually] with t ht
    have hle : facePotential p r ≤ facePotential p (z t) := hmin (affine_mem hr.1 hq t ht)
    simpa only [z, zero_mul, add_zero] using hle
  let grad := fun i => Real.log (r i) + 1 - Real.log (p i)
  have hdiff (i : ι) : HasDerivAt (fun t => z t i * Real.log (z t i) - z t i * Real.log (p i))
      (v i * grad i) 0 := by
    by_cases hi : r i = 0
    · have hqi : q i = 0 := by_contra fun h => hd i h hi
      simpa [z, v, hi, hqi] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · have hz : HasDerivAt (fun t => z t i) (v i) 0 := by
        simpa [z] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i)
      have hz0 : z 0 i = r i := by simp [z]
      have hlog := (Real.hasDerivAt_mul_log (hz0 ▸ hi : z 0 i ≠ 0)).comp 0 hz
      convert! hlog.sub (hz.mul_const (Real.log (p i))) using 1
      rw [hz0]
      dsimp [grad]
      ring
  have hderiv : HasDerivAt (fun t => facePotential p (z t)) (∑ i, v i * grad i) 0 :=
    HasDerivAt.fun_sum (fun i _ => hdiff i)
  have hzero := hlocal.hasDerivAt_eq_zero hderiv
  have hvsum : ∑ i, v i = 0 := by simp [v, Finset.sum_sub_distrib, hq.1.2, hr.1.1.2]
  apply kl_pythagorean_of_expectation hd (hdom r)
  have heq (i : ι) : v i * grad i =
      q i * (Real.log (r i) - Real.log (p i)) - r i * (Real.log (r i) - Real.log (p i)) + v i := by
    dsimp [grad, v]
    ring
  simp_rw [heq] at hzero
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hvsum, add_zero, sub_eq_zero] at hzero
  exact hzero

/-- One sequential pass suffices if the second projection retains the first
moment constraints. The first family's positive feasible point gives the
intermediate reference full support. This is a finite, two-family clause of §12.3. -/
theorem one_pass_projection_of_retained {J K : Type*} {f : J → ι → ℝ} {c : J → ℝ}
    {g : K → ι → ℝ} {d : K → ℝ} {p r s : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hpos : ∃ x ∈ momentFamily f c, ∀ i, 0 < x i)
    (hr : r ∈ minimizers (fun x => updateCost x p) (momentFamily f c))
    (hs : s ∈ minimizers (fun x => updateCost x r) (momentFamily g d))
    (hretained : s ∈ momentFamily f c) :
    s ∈ minimizers (fun x => updateCost x p) (momentFamily f c ∩ momentFamily g d) := by
  obtain ⟨x, hx, hfull⟩ := hpos
  have hxr := dominated_by_face_minimizer (convex_momentFamily f c) (fun z hz => hz.1.1)
    hr.1 (minOn_of_positive_prior hp hr) hx
  have hrpos (i : ι) : 0 < r i := lt_of_le_of_ne (hr.1.1.1 i) (Ne.symm (hxr i (hfull i).ne'))
  refine ⟨⟨hretained, hs.1⟩, fun y hy => ?_⟩
  have hys := dominated_by_face_minimizer (convex_momentFamily g d) (fun z hz => hz.1.1)
    hs.1 (minOn_of_positive_prior hrpos hs) hy.2
  change updateCost s p ≤ updateCost y p
  rw [updateCost_finite (fun i _ => (hp i).ne'), updateCost_finite (fun i _ => (hp i).ne'),
    WithTop.coe_le_coe]
  linarith [kl_pythagorean_moment_projection hp hr hretained,
    kl_pythagorean_moment_projection hp hr hy.1, kl_pythagorean_moment_projection hrpos hs hy.2,
    kl_nonneg hy.2.1 hs.1.1 hys]

end Foundation.Information
