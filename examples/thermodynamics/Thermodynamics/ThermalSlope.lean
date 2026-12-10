import Thermodynamics.FiniteGibbs

namespace Sphere.Thermodynamics
noncomputable section
variable {ι : Type*} [Fintype ι]

def wt (q E : ι → ℝ) (β : ℝ) (i : ι) : ℝ := q i * Real.exp (-β * E i)
def moment (q E : ι → ℝ) (n : ℕ) (β : ℝ) : ℝ := ∑ i, wt q E β i * E i ^ n

theorem hasDeriv_moment (q E : ι → ℝ) (n : ℕ) (β : ℝ) :
    HasDerivAt (moment q E n) (-moment q E (n+1) β) β := by
  have hi (i : ι) : HasDerivAt (fun b => wt q E b i * E i ^ n)
      (-(wt q E β i * E i ^ (n+1))) β := by
    have h := ((((hasDerivAt_id β).neg.mul_const (E i)).exp).const_mul (q i)).mul_const (E i ^ n)
    convert h using 1
    · funext b
      rfl
    · change -(q i * Real.exp (-β * E i) * E i ^ (n+1)) =
        q i * (Real.exp (-β * E i) * (-1 * E i)) * E i ^ n
      rw [pow_succ]
      ring
  unfold moment
  rw [← Finset.sum_neg_distrib]
  convert (HasDerivAt.sum (u:=Finset.univ) fun i _ => hi i) using 1
  funext b
  rw [Finset.sum_apply]

theorem mean_as_ratio (q E : ι → ℝ) (β : ℝ) :
    mean (gibbs q E β) E = moment q E 1 β / partition q E β := by
  simp only [mean, gibbs, moment, wt, pow_one, div_mul_eq_mul_div, Finset.sum_div]

theorem hasDeriv_energy [Nonempty ι] (q E : ι → ℝ) (β : ℝ) (hq : ∀ i, 0 < q i) :
    HasDerivAt (fun t => mean (gibbs q E t) E)
      (-moment q E 2 β / partition q E β +
        (mean (gibbs q E β) E)^2) β := by
  have hpart : (fun b => partition q E b) = moment q E 0 := by
    funext b
    simp [partition, moment, wt]
  have hD := (hasDeriv_moment q E 1 β).div
    (hasDeriv_moment q E 0 β) (by
      rw [← hpart]; exact (partition_positive q E β hq).ne')
  simp_rw [← hpart] at hD
  simp_rw [mean_as_ratio]
  convert hD using 1
  norm_num
  have hn := (partition_positive q E β hq).ne'
  field_simp

theorem hasDeriv_energy_variance [Nonempty ι] (q E : ι → ℝ) (β : ℝ)
    (hq : ∀ i, 0 < q i) :
    HasDerivAt (fun t => mean (gibbs q E t) E)
      (-(∑ i, gibbs q E β i * (E i - mean (gibbs q E β) E)^2)) β := by
  let p := gibbs q E β
  let μ := mean p E
  have g1 : ∑ i, p i = 1 := gibbs_sum q E β hq
  have g2 : (∑ i, p i * E i^2) = moment q E 2 β / partition q E β := by
    simp only [p,gibbs,moment,wt,div_mul_eq_mul_div,Finset.sum_div]
  have expand : (∑ i, p i * (E i-μ)^2) = moment q E 2 β / partition q E β - μ^2 := by
    calc
      (∑ i, p i * (E i-μ)^2) =
        ∑ i, (p i * E i^2 - (2*μ)*(p i * E i) + μ^2*p i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = moment q E 2 β / partition q E β - μ^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, g2, g1]
        change _ - (2*μ)*μ + _ = _
        ring
  change HasDerivAt (fun t => mean (gibbs q E t) E) (-(∑ i, p i*(E i-μ)^2)) β
  rw [expand, neg_sub]
  convert hasDeriv_energy q E β hq using 1; ring

/-- Provided the finite spectrum contains two different values, one
achievable mean cannot correspond to two different inverse temperatures. -/
theorem mean_strictAnti [Nonempty ι] (q E : ι → ℝ)
    (hq : ∀ i, 0 < q i) (he : ∃ i j, E i ≠ E j) :
    StrictAnti (fun β => mean (gibbs q E β) E) := by
  apply strictAnti_of_hasDerivAt_neg (fun β => hasDeriv_energy_variance q E β hq)
  intro β
  have hn : ∃ i, E i ≠ mean (gibbs q E β) E := by
    by_contra! hall
    obtain ⟨i,j,hij⟩ := he
    exact hij ((hall i).trans (hall j).symm)
  obtain ⟨i,hi⟩ := hn
  have hp := Finset.sum_lt_sum (s:=Finset.univ)
    (fun j _ => show (0 : ℝ) ≤ gibbs q E β j * (E j - mean (gibbs q E β) E)^2
      from mul_nonneg (gibbs_positive q E β hq j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (gibbs_positive q E β hq i)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
  rw [Finset.sum_const_zero] at hp
  exact neg_neg_of_pos hp

#print axioms hasDeriv_moment
#print axioms hasDeriv_energy
#print axioms hasDeriv_energy_variance
#print axioms mean_strictAnti
end
end Sphere.Thermodynamics
