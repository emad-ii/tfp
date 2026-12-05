import Foundation.ProjectionGeometry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite reference families and the exponential representation for moment completions. -/
noncomputable section
namespace Foundation.Information
open scoped BigOperators Topology
open Filter

variable {ι J : Type*} [Fintype ι]

/-- All finite optima on the support of one finite reference. The domain check
prevents an unsupported law from winning by Lean's totalized real division. -/
def completions (m : ι → ℝ) (C : Set (ι → ℝ)) : Set (ι → ℝ) :=
  minimizers (fun q => kl q m) (C ∩ {q | Dominated q m})

/-- The full answer indexed by permitted reference cases, including unattained
cases. The caller supplies nonnegative reference weights and feasible laws. -/
def priorAnswer {R : Type*} (allowed : Set R) (ref : R → ι → ℝ) (C : Set (ι → ℝ)) :
    Set (R × (ι → ℝ)) × Set R :=
  ({a | a.1 ∈ allowed ∧ a.2 ∈ completions (ref a.1) C},
   {r | r ∈ allowed ∧ completions (ref r) C = ∅})

theorem completions_scale (m : ι → ℝ) (C : Set (ι → ℝ)) (hC : ∀ q ∈ C, IsLaw q)
    {a : ℝ} (ha : 0 < a) : completions (fun i => a * m i) C = completions m C := by
  have hsup (q : ι → ℝ) : Dominated q (fun i => a * m i) ↔ Dominated q m := by
    simp [Dominated, ha.ne']
  have hface : {q | Dominated q (fun i => a * m i)} = {q | Dominated q m} := Set.ext hsup
  unfold completions
  rw [hface]
  ext x
  constructor <;> rintro ⟨hx,h⟩ <;> refine ⟨hx, fun y hy => ?_⟩
  · have hxy := h y hy
    dsimp only at hxy
    rwa [kl_scale_reference (hC x hx.1) hx.2 ha, kl_scale_reference (hC y hy.1) hy.2 ha,
         sub_le_sub_iff_right] at hxy
  · dsimp only
    rw [kl_scale_reference (hC x hx.1) hx.2 ha, kl_scale_reference (hC y hy.1) hy.2 ha,
        sub_le_sub_iff_right]
    exact h y hy

/-- A separate change of positive scale in each reference leaves both components intact. -/
theorem priorAnswer_scale {R : Type*} (allowed : Set R) (ref : R → ι → ℝ)
    (C : Set (ι → ℝ)) (hC : ∀ q ∈ C, IsLaw q)
    (c : R → ℝ) (hc : ∀ r ∈ allowed, 0 < c r) :
    priorAnswer allowed (fun r i => c r * ref r i) C = priorAnswer allowed ref C := by
  have hmin (r : R) (hr : r ∈ allowed) := completions_scale (ref r) C hC (hc r hr)
  apply Prod.ext
  · ext ⟨r,q⟩
    by_cases hr : r ∈ allowed <;> simp [priorAnswer,hr,hmin]
  · ext r
    by_cases hr : r ∈ allowed <;> simp [priorAnswer,hr,hmin]

/-- Finite partition function for a log density relative to a reference. -/
def partition (m u : ι → ℝ) : ℝ := ∑ i, m i * Real.exp (u i)

def tilt (m u : ι → ℝ) (i : ι) := m i * Real.exp (u i) / partition m u

theorem partition_pos [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (u : ι → ℝ) :
    0 < partition m u :=
  Finset.sum_pos (fun i _ => mul_pos (hm i) (Real.exp_pos _)) Finset.univ_nonempty

theorem tilt_pos [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (u : ι → ℝ) (i : ι) :
    0 < tilt m u i := div_pos (mul_pos (hm i) (Real.exp_pos _)) (partition_pos hm u)

theorem tilt_law [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (u : ι → ℝ) :
    IsLaw (tilt m u) := by
  refine ⟨fun i => (tilt_pos hm u i).le, ?_⟩
  simp only [tilt, ← Finset.sum_div]
  exact div_self (partition_pos hm u).ne'

private theorem log_tilt [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (u : ι → ℝ) (i : ι) :
    Real.log (tilt m u i) - Real.log (m i) = u i - Real.log (partition m u) := by
  rw [tilt, Real.log_div (mul_ne_zero (hm i).ne' (Real.exp_ne_zero _)) (partition_pos hm u).ne',
    Real.log_mul (hm i).ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- A feasible exponential tilt minimizes KL uniquely among laws sharing its moment.
Here the log tilt can be any linear combination of the named constraint functions. -/
theorem tilt_minimizes [Nonempty ι] {m u q : ι → ℝ} (hm : ∀ i, 0 < m i) (hq : IsLaw q)
    (he : (∑ i, q i * u i) = ∑ i, tilt m u i * u i) :
    kl (tilt m u) m ≤ kl q m ∧ (kl (tilt m u) m = kl q m ↔ q = tilt m u) := by
  have ht := tilt_law hm u
  have hd : Dominated q (tilt m u) := fun i _ => (tilt_pos hm u i).ne'
  have hpy := kl_pythagorean_of_expectation (p := m) hd (fun i _ => (hm i).ne') (by
    simp_rw [log_tilt hm u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, ht.2, he])
  have hnn := kl_nonneg hq ht hd
  rw [hpy]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    exact (kl_eq_zero_iff hq ht hd).mp (by linarith)
  · rintro rfl
    simp

private def weightForm (g : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun x => ∑ i, x i * g i
  map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro t x; simp [mul_assoc, Finset.mul_sum]

/-- Every interior attained finite moment projection is an exponential tilt.
No independence of the feature rows is required; their coefficients may be nonunique. -/
theorem interior_projection_is_tilt [Fintype J]
    {r m : ι → ℝ} {f : J → ι → ℝ} {c : J → ℝ}
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i)
    (hmin : r ∈ minimizers (fun z => updateCost z m) (momentFamily f c)) :
    ∃ coeff : J → ℝ, r = tilt m (fun i => ∑ j, coeff j * f j i) := by
  classical
  let g (i : ι) := Real.log (r i) - Real.log (m i)
  let feat : Option J → ι → ℝ := fun j => j.elim (fun _ => 1) f
  let L (j : Option J) := weightForm (feat j)
  have hkernel : ⨅ j, LinearMap.ker (L j) ≤ LinearMap.ker (weightForm g) := by
    intro v hv
    have hz (j : Option J) : (∑ i, v i * feat j i) = 0 :=
      ((Submodule.mem_iInf _).mp hv j : (L j) v = 0)
    have hsum : ∑ i, v i = 0 := by simpa [feat] using hz none
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < r i + t*v i := by
      rw [Filter.eventually_all]
      intro i
      have hcont : ContinuousAt (fun t : ℝ => r i + t*v i) 0 := by fun_prop
      exact hcont.tendsto.eventually (eventually_gt_nhds (by simpa using hr i))
    obtain ⟨t, ht, htpos⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and
      self_mem_nhdsWithin).exists
    let q (i : ι) := r i + t*v i
    have hlaw : IsLaw q := by
      refine ⟨fun i => (ht i).le, ?_⟩
      simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hmin.1.1.2]
    have hq : q ∈ momentFamily f c := by
      refine ⟨hlaw, fun j => ?_⟩
      have hfj := hz (some j)
      simp only [feat,Option.elim_some] at hfj
      simp [q, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hfj, hmin.1.2 j]
    have he := kl_pythagorean_moment_projection hm hmin hq
    rw [kl_three_point (q := q) (r := r) (p := m) (fun i _ => (hr i).ne')
      (fun i _ => (hm i).ne'), add_right_inj] at he
    rw [kl_three_point (q := r) (r := r) (p := m) (fun _ h => h) (fun i _ => (hm i).ne'),
      kl_self, zero_add] at he
    change (∑ i, (r i + t*v i)*g i) = ∑ i, r i*g i at he
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, add_eq_left] at he
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt htpos)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hkernel)
  let u (i : ι) := ∑ j, w (some j) * f j i
  have hlog (i : ι) : g i = w none + u i := by
    have he := LinearMap.congr_fun hw (Pi.single i 1)
    simpa [L,weightForm,feat,Fintype.sum_option,Pi.single_apply,u] using he.symm
  have hrep (i : ι) : r i = Real.exp (w none) * (m i * Real.exp (u i)) := by
    have he := congrArg Real.exp (hlog i)
    rw [show g i = Real.log (r i) - Real.log (m i) from rfl, Real.exp_sub,
        Real.exp_log (hr i), Real.exp_log (hm i), Real.exp_add] at he
    have hh := (div_eq_iff (hm i).ne').mp he
    simpa [mul_assoc, mul_comm, mul_left_comm] using hh
  have hnorm : Real.exp (w none) * partition m u = 1 := by
    simpa [partition, Finset.mul_sum, ← hrep] using hmin.1.1.2
  refine ⟨fun j => w (some j), funext fun i => ?_⟩
  change r i = m i * Real.exp (u i) / partition m u
  have hne : partition m u ≠ 0 := by intro h; simp [h] at hnorm
  apply (eq_div_iff hne).mpr
  rw [hrep i]
  linear_combination (m i * Real.exp (u i)) * hnorm

/-- Normalization and full permutation symmetry of the atom weights force the
normalized counting law on the specified finite nonempty alphabet. -/
theorem invariant_law_is_uniform [Nonempty ι] {p : ι → ℝ} (hp : IsLaw p)
    (hsym : ∀ e : ι ≃ ι, p ∘ e = p) : p = uniform ι := by
  classical
  funext i
  have hc : ∀ j, p j = p i := fun j => by simpa using congrFun (hsym (Equiv.swap i j)) i
  have hn := hp.2
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change p i = (Fintype.card ι : ℝ)⁻¹
  rw [← one_div]
  apply (eq_div_iff hcard).mpr
  simpa [mul_comm] using hn

/-- On the entire finite simplex each positive normalized reference completes to itself.
Distinct permitted references therefore give distinct members of the indexed answer. -/
theorem unrestricted_reference_completion {p : ι → ℝ} (hp : IsLaw p) (hpos : ∀ i, 0 < p i) :
    minimizers (fun q => kl q p) {q | IsLaw q} = {p} := by
  ext q
  constructor
  · rintro ⟨hq,hmin⟩
    have hd : Dominated q p := fun i _ => (hpos i).ne'
    have hle := hmin p hp
    change kl q p ≤ kl p p at hle
    rw [kl_self] at hle
    exact (kl_eq_zero_iff hq hp hd).mp (le_antisymm hle (kl_nonneg hq hp hd))
  · intro hm
    change q = p at hm
    subst q
    refine ⟨hp, fun r hr => ?_⟩
    change kl p p ≤ kl r p
    rw [kl_self]
    exact kl_nonneg hr hp (fun i _ => (hpos i).ne')

end Foundation.Information
