import Foundation.InformationCharacterization

open scoped BigOperators
open Foundation.Information

namespace Foundation.ChannelBayes

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def posterior (p : ι → ℝ) (K : ι → κ → ℝ) (s : κ) (i : ι) : ℝ :=
  p i * K i s / push p K s

/-- Positive predictive evidence gives a unique posterior from its
joint-probability identities. The denominator is a theorem hypothesis. -/
theorem finite_channel_update {p : ι → ℝ} {K : ι → κ → ℝ}
    (hp : IsLaw p) (hK : ∀ i, IsLaw (K i)) (s : κ)
    (hs : 0 < push p K s) :
    IsLaw (posterior p K s) ∧
    ∀ q : ι → ℝ, (∀ i, q i * push p K s = p i * K i s) → q = posterior p K s := by
  constructor
  · constructor
    · intro i
      exact div_nonneg (mul_nonneg (hp.1 i) ((hK i).1 s)) hs.le
    · simp only [posterior, ← Finset.sum_div]
      change push p K s / push p K s = 1
      exact div_self hs.ne'
  · intro q h
    funext i
    exact (eq_div_iff hs.ne').2 (h i)

/-- With predictive probability zero, the cleared Bayes equations impose
no restrictions at the signal: every prior-weighted likelihood vanishes. -/
theorem null_signal_not_identified {p : ι → ℝ} {K : ι → κ → ℝ}
    (hp : IsLaw p) (hK : ∀ i, IsLaw (K i)) (s : κ)
    (hs : push p K s = 0) (q : ι → ℝ) (i : ι) :
    q i * push p K s = p i * K i s := by
  have hh : p i * K i s ≤ push p K s :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp.1 j) ((hK j).1 s))
      (Finset.mem_univ i)
  rw [hs, mul_zero]
  exact (le_antisymm (hh.trans_eq hs) (mul_nonneg (hp.1 i) ((hK i).1 s))).symm

/-- A balanced hidden truth makes the observed signal frequency
identical for every accuracy of a symmetric binary channel. -/
theorem unanchored_accuracy (r r' : ℝ) :
    (1/2:ℝ) * r + (1-1/2) * (1-r) = (1/2:ℝ) * r' + (1-1/2) * (1-r') := by ring

#print axioms finite_channel_update
#print axioms null_signal_not_identified
#print axioms unanchored_accuracy

end Foundation.ChannelBayes
