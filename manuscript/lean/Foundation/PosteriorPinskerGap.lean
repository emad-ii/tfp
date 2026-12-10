import Foundation.PosteriorLikelihoodGap
import Foundation.FinitePinsker

open Filter
open scoped BigOperators Topology
open Foundation.Information Foundation.PosteriorKLSupport

namespace Foundation.PosteriorPinskerGap

/-- This is the same real-valued divergence as in the Pinsker theorem, on the
branch where the numerator's support is contained in the denominator's. -/
theorem physical_gap {A : Type} [Fintype A] {r p q : A → ℝ}
    (hr : IsLaw r) (hq : IsLaw q) (hs : ∀ a, 0 < r a → 0 < q a)
    {ε : ℝ} (he : 0 ≤ ε)
    (hnear : (∑ a, |r a - p a|) ≤ ε / 2)
    (hfar : ε ≤ ∑ a, |p a - q a|) :
    ε^2 / 8 ≤ finiteKL r q := by
  have hdom : Dominated r q := fun a ha ↦
    (hs a (lt_of_le_of_ne (hr.1 a) (Ne.symm ha))).ne'
  have htriangle : (∑ a, |p a - q a|) ≤
      (∑ a, |r a - p a|) + (∑ a, |r a - q a|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    have h := abs_add_le (p a - r a) (r a - q a)
    rw [show p a - r a + (r a - q a) = p a - q a by ring, abs_sub_comm (p a) (r a)] at h
    exact h
  have hsep : ε / 2 ≤ ∑ a, |r a - q a| := by linarith
  have hsq : (ε / 4)^2 ≤ ((∑ a, |r a - q a|) / 2)^2 :=
    sq_le_sq' (by linarith) (by linarith)
  change ε^2 / 8 ≤ kl r q
  linarith [Foundation.FinitePinsker.finite_pinsker hr hq hdom]

/-- Uniform across all separated candidates on the empirical support: one
eventual sample-size bound suffices; it is not chosen candidate by candidate. -/
theorem uniform_supported_numerator {A : Type} [Fintype A]
    (r : ℕ → A → ℝ) (p : A → ℝ)
    (hr : ∀ᶠ n in atTop, IsLaw (r n))
    (hp : ∀ n a, 0 < r n a → 0 < p a)
    (hconv : ∀ a, Tendsto (fun n ↦ r n a) atTop (𝓝 (p a)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q : A → ℝ, IsLaw q →
      (∀ a, 0 < r n a → 0 < q a) → (ε ≤ ∑ a, |p a - q a|) →
      (∑ a, r n a * supportLogRatio p q a) ≤ -(ε^2 / 16) := by
  have hd : Tendsto (fun n ↦ ∑ a, |r n a - p a|) atTop (𝓝 0) := by
    have hz (a : A) : Tendsto (fun n ↦ |r n a - p a|) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ p a) atTop (𝓝 (p a)) := tendsto_const_nhds
      simpa only [sub_self, abs_zero] using ((hconv a).sub hc).abs
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum (s := Finset.univ) fun a _ ↦ hz a)
  have hkl := Foundation.PosteriorLikelihoodGap.finiteKL_empirical_tendsto_zero r p hconv
  have hnear := hd.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))
  have hsmall := hkl.eventually (gt_mem_nhds (show 0 < ε^2 / 16 by positivity))
  filter_upwards [hr, hnear, hsmall] with n hn hnear hsmall
  intro q hq hs hfar
  have hlarge := physical_gap hn hq hs he.le (le_of_lt hnear) hfar
  have hbound := Foundation.PosteriorLikelihoodGap.sum_log_ratio_le_of_KL_separation
    (r n) p q hn.1 (hp n) hs (le_of_lt hsmall) hlarge
  linarith

/-- The actual empirical record is on the probability simplex for every
nonempty sample. No full-support premise is needed. -/
theorem empirical_is_law {Ω : Type*} {A : Type} [Fintype A] [DecidableEq A]
    (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) (hn : 0 < n) :
    IsLaw (fun a ↦ Foundation.EmpiricalFrequencies.frequency X a n ω) := by
  refine ⟨?_, ?_⟩
  · intro a
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun i _ ↦ by split <;> norm_num
  · have h := Foundation.PosteriorLikelihoodIdentity.frequency_grouping
        X ω n (fun _ ↦ (1 : ℝ))
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa [hnr] using h.symm

/-- The exact grouped likelihood needs positivity only at actually observed
cells. In particular, a candidate on a boundary face is not assumed to have
positive mass at unsampled true-support cells. -/
theorem grouped_log_on_observed {Ω A : Type*} [Fintype A] [DecidableEq A]
    (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) (p q : A → ℝ)
    (hp : ∀ i ∈ Finset.range n, 0 < p (X i ω))
    (hq : ∀ i ∈ Finset.range n, 0 < q (X i ω)) :
    Real.log (∏ i ∈ Finset.range n, q (X i ω) / p (X i ω)) / n =
      ∑ a, Foundation.EmpiricalFrequencies.frequency X a n ω * supportLogRatio p q a := by
  rw [Real.log_prod (fun i hi ↦ (div_pos (hq i hi) (hp i hi)).ne')]
  rw [← Foundation.PosteriorLikelihoodIdentity.frequency_grouping]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [supportLogRatio, hp i hi]

#print axioms empirical_is_law
#print axioms grouped_log_on_observed
#print axioms physical_gap
#print axioms uniform_supported_numerator

end Foundation.PosteriorPinskerGap
