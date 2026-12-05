import Foundation.Entropy
import Foundation.Refinement

/-! A finite characterization of KL using support-face accounting.
The diagonal experiment extracts the difference between two point scores. -/

noncomputable section

namespace Foundation.Information

open scoped BigOperators NNReal NNRat

open Foundation.Probability Foundation.Probability.RefinementGrid in
/-- For fixed total change d, a continuous branch contribution on the specified
probability scale, additive on symmetric rational refinements, is q times d. -/
theorem branch_contribution (w : unitInterval → ℝ) (d : ℝ) (hc : Continuous w)
    (h1 : w 1 = d)
    (hadd : ∀ a b c : RationalUnit, (a : ℚ) + b = c →
      w (realUnit.mark c) = w (realUnit.mark a) + w (realUnit.mark b))
    (q : unitInterval) : w q = (q : ℝ) * d := by
  let v (t : unitInterval) := w t + (1-d) * (t : ℝ)
  have hv := realUnit.unique_normalized_additive_coordinate (v := v)
    (hc.add (continuous_const.mul continuous_subtype_val)) (by
      have he : realUnit.mark ⟨1, by constructor <;> norm_num⟩ = (1 : unitInterval) := by
        apply Subtype.ext
        change ((1 : ℚ) : ℝ) = 1
        norm_num
      rw [he]
      simp [v,h1]) (by
      intro a b c habc
      have he : ((a : ℚ) : ℝ) + ((b : ℚ) : ℝ) = ((c : ℚ) : ℝ) := by exact_mod_cast habc
      simp only [v, hadd a b c habc]
      change _ + (1-d)*((c:ℚ):ℝ) = _ + (1-d)*((a:ℚ):ℝ) + (_ + (1-d)*((b:ℚ):ℝ))
      rw [← he]
      ring)
  have h := congrFun hv q
  rw [realUnit_coordinate] at h
  dsimp [v] at h
  linarith


/-- A nonnegative additive function on the nonnegative reals is linear, by rational order density. -/
private theorem nonnegative_additive_linear (f : ℝ≥0 →+ ℝ) (hn : ∀ x, 0 ≤ f x)
    (hk : 0 < f 1) (x : ℝ≥0) : f x = (x : ℝ) * f 1 := by
  have hm : Monotone f := by
    intro a b hab
    obtain ⟨d, rfl⟩ := exists_add_of_le hab
    simpa [map_add] using hn d
  have hr (r : ℚ≥0) : f (r : ℝ≥0) = (r : ℝ) * f 1 := by
    simpa only [smul_eq_mul, mul_one] using (map_nnratCast_smul f ℝ≥0 ℝ r (1 : ℝ≥0))
  have between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ r : ℚ≥0, a < (r : ℝ) ∧ (r : ℝ) < b := by
    obtain ⟨t, hat, htb⟩ := exists_rat_btwn hab
    have ht : 0 ≤ t := by exact_mod_cast ha.trans hat.le
    exact ⟨⟨t,ht⟩, by exact_mod_cast hat, by exact_mod_cast htb⟩
  apply (div_eq_iff hk.ne').mp
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, hxr, hrf⟩ := between x.2 h
    have hle : x ≤ (r : ℝ≥0) := by exact_mod_cast hxr.le
    have hbound := hm hle
    rw [hr] at hbound
    linarith [(lt_div_iff₀ hk).mp hrf]
  · by_contra! h
    obtain ⟨r, hfr, hrx⟩ := between (div_nonneg (hn x) hk.le) h
    have hle : (r : ℝ≥0) ≤ x := by exact_mod_cast hrx.le
    have hbound := hm hle
    rw [hr] at hbound
    linarith [(div_lt_iff₀ hk).mp hfr]

/-- Multiplicative composition and nonnegative scores determine the logarithm
on positive probabilities. Strictness at one nontrivial transition sets the sign. -/
theorem point_score_log {s : ℝ → ℝ}
    (hm : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, s (x*y) = s x + s y)
    (hn : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ s x)
    (hk : 0 < s (Real.exp (-1))) :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, s x = -Real.log x * s (Real.exp (-1)) := by
  have he (a : ℝ≥0) : Real.exp (-(a : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.2)⟩
  let f : ℝ≥0 →+ ℝ := {
    toFun := fun a => s (Real.exp (-(a : ℝ)))
    map_zero' := by
      have h := hm 1 ⟨zero_lt_one, le_rfl⟩ 1 ⟨zero_lt_one, le_rfl⟩
      simp at h ⊢
      exact h
    map_add' := by
      intro a b
      simpa [neg_add_rev, Real.exp_add, add_comm, mul_comm] using hm _ (he a) _ (he b) }
  intro x hx
  let a : ℝ≥0 := ⟨-Real.log x, neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)⟩
  have hf : 0 < f 1 := by simpa [f] using hk
  have h := nonnegative_additive_linear f (fun z => hn _ (he z)) hf a
  change s (Real.exp (- -Real.log x)) = -Real.log x * s (Real.exp (-1)) at h
  simpa [Real.exp_log hx.1] using h

/-- A deterministic law supported on one specified atom. -/
def point {α : Type} (i : α) : α → ℝ := by
  classical exact fun j => if j = i then 1 else 0

theorem point_law {α : Type} [Fintype α] (i : α) : IsLaw (point i) := by
  classical
  constructor
  · intro j
    simp only [point]
    split <;> norm_num
  · simp [point]

def binary (t : ℝ) : Bool → ℝ := fun b => if b then t else 1-t

theorem binary_law {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsLaw (binary t) := by
  constructor
  · intro b
    cases b <;> simp [binary, ht.1, ht.2]
  · simp [binary]

def joint {α β : Type} (w : α → ℝ) (k : α → β → ℝ) : α × β → ℝ :=
  fun a => w a.1 * k a.1 a.2

def push {α β : Type} [Fintype α] (w : α → ℝ) (k : α → β → ℝ) : β → ℝ :=
  fun j => ∑ i, w i * k i j

theorem joint_law {α β : Type} [Fintype α] [Fintype β]
    {w : α → ℝ} {k : α → β → ℝ} (hw : IsLaw w) (hk : ∀ i, IsLaw (k i)) :
    IsLaw (joint w k) := by
  refine ⟨fun ⟨i,j⟩ => mul_nonneg (hw.1 i) ((hk i).1 j), ?_⟩
  simp only [joint, Fintype.sum_prod_type, ← Finset.mul_sum, (hk _).2, mul_one, hw.2]

/-- An arbitrary real score on finite supported transitions. Behavior off the
dominated domain is unrestricted. Each law below is a branch premise. -/
structure Accounting where
  cost : {α : Type} → [Fintype α] → (α → ℝ) → (α → ℝ) → ℝ
  self : ∀ {α : Type} [Fintype α] (p : α → ℝ), IsLaw p → cost p p = 0
  positive : ∀ {α : Type} [Fintype α] (q p : α → ℝ), IsLaw q → IsLaw p →
    Dominated q p → q ≠ p → 0 < cost q p
  swap : ∀ {α β : Type} [Fintype α] [Fintype β] (q p : α × β → ℝ),
    IsLaw q → IsLaw p → Dominated q p →
    cost (q ∘ Prod.swap) (p ∘ Prod.swap) = cost q p
  chain : ∀ {α β : Type} [Fintype α] [Fintype β]
    (q p : α → ℝ) (r s : α → β → ℝ),
    IsLaw q → IsLaw p → (∀ i, IsLaw (r i)) → (∀ i, IsLaw (s i)) →
    Dominated q p → (∀ i, q i ≠ 0 → Dominated (r i) (s i)) →
    cost (joint q r) (joint p s) = cost q p + ∑ i, q i * cost (r i) (s i)
variable (A : Accounting)

/-- A common stochastic observation maps probability laws to probability laws. -/
theorem push_law {α β : Type} [Fintype α] [Fintype β]
    {q : α → ℝ} {k : α → β → ℝ} (hq : IsLaw q) (hk : ∀ i, IsLaw (k i)) :
    IsLaw (push q k) := by
  refine ⟨fun j => Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) ((hk i).1 j)), ?_⟩
  simp only [push]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (hk _).2, mul_one, hq.2]

theorem push_dom {α β : Type} [Fintype α] [Fintype β]
    {q p : α → ℝ} {k : α → β → ℝ} (hp : IsLaw p) (hk : ∀ i, IsLaw (k i)) (hs : Dominated q p) :
    Dominated (push q k) (push p k) := by
  intro j hq hpzero
  apply hq
  apply Finset.sum_eq_zero
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp.1 i) ((hk i).1 j))).mp hpzero i hi
  rcases mul_eq_zero.mp hz with hi | hi
  · exact mul_eq_zero.mpr (Or.inl (not_not.mp (fun h => hs i h hi)))
  · exact mul_eq_zero.mpr (Or.inr hi)

/-- Reverse conditional with an arbitrary normalized fallback law on null outputs. -/
private def reverseKernel {α β : Type} [Fintype α] (q : α → ℝ)
    (k : α → β → ℝ) (j : β) (i : α) : ℝ :=
  if push q k j = 0 then q i else q i * k i j / push q k j

private theorem reverseKernel_law {α β : Type} [Fintype α] [Fintype β] {q : α → ℝ}
    {k : α → β → ℝ} (hq : IsLaw q) (hk : ∀ i, IsLaw (k i)) (j : β) :
    IsLaw (reverseKernel q k j) := by
  by_cases hz : push q k j = 0
  · have he : reverseKernel q k j = q := by funext i; simp [reverseKernel,hz]
    rwa [he]
  · refine ⟨fun i => ?_, ?_⟩
    · simp only [reverseKernel, hz, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hq.1 i) ((hk i).1 j)) ((push_law hq hk).1 j)
    · simp only [reverseKernel, hz, ↓reduceIte, ← Finset.sum_div]
      exact div_self hz

private theorem reverseKernel_joint {α β : Type} [Fintype α] [Fintype β] {q : α → ℝ}
    {k : α → β → ℝ} (hq : IsLaw q) (hk : ∀ i, IsLaw (k i)) :
    (joint q k) ∘ Prod.swap = joint (push q k) (reverseKernel q k) := by
  funext ⟨j,i⟩
  change q i * k i j = push q k j * _
  by_cases h : push q k j = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hq.1 a) ((hk a).1 j))).mp h i (Finset.mem_univ i)
  · simp only [reverseKernel,h,↓reduceIte]
    field_simp

/-- Decomposing the same observed joint law twice proves contraction for every
accounting score. No independent data-processing postulate is needed. -/
theorem Accounting.contraction (A : Accounting) {α β : Type} [Fintype α] [Fintype β]
    (q p : α → ℝ) (k : α → β → ℝ) (hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p)
    (hk : ∀ i, IsLaw (k i)) : A.cost (push q k) (push p k) ≤ A.cost q p := by
  have hsp := push_dom hp hk hs
  have hrev (j : β) (hj : push q k j ≠ 0) :
      Dominated (reverseKernel q k j) (reverseKernel p k j) := by
    intro i hi
    simp only [reverseKernel, hj, hsp j hj, ↓reduceIte] at hi ⊢
    have hiq := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hi).1)
    exact div_ne_zero (mul_ne_zero (hs i hiq.1) hiq.2) (hsp j hj)
  have hdom : Dominated (joint q k) (joint p k) := by
    intro a ha
    obtain ⟨i,j⟩ := a
    have h := mul_ne_zero_iff.mp ha
    exact mul_ne_zero (hs i h.1) h.2
  have hswap := A.swap _ _ (joint_law hq hk) (joint_law hp hk) hdom
  rw [reverseKernel_joint hq hk, reverseKernel_joint hp hk,
      A.chain _ _ _ _ (push_law hq hk) (push_law hp hk) (reverseKernel_law hq hk)
        (reverseKernel_law hp hk) hsp hrev,
      A.chain _ _ _ _ hq hp hk hk hs (fun _ _ _ h => h)] at hswap
  simp_rw [A.self _ (hk _), mul_zero, Finset.sum_const_zero, add_zero] at hswap
  rw [← hswap]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : push q k j = 0
  · simp [hj]
  have hn : 0 ≤ A.cost (reverseKernel q k j) (reverseKernel p k j) := by
    by_cases he : reverseKernel q k j = reverseKernel p k j
    · rw [he, A.self _ (reverseKernel_law hp hk j)]
    · exact (A.positive _ _ (reverseKernel_law hq hk j) (reverseKernel_law hp hk j)
        (hrev j hj) he).le
  exact mul_nonneg ((push_law hq hk).1 j) hn


def Accounting.atomScore (t : ℝ) : ℝ := A.cost (point true) (binary t)

private theorem point_dom {α : Type} [Fintype α] {i : α} {p : α → ℝ}
    (hi : p i ≠ 0) : Dominated (point i) p := by
  classical
  intro j hj
  by_cases h : j = i
  · exact h ▸ hi
  · simp [point,h] at hj

private theorem coord_le_one {α : Type} [Fintype α] {p : α → ℝ} (hp : IsLaw p) (i : α) :
    p i ≤ 1 := hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

private theorem complement_sum {α : Type} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : IsLaw p) (i : α) :
    ∑ j, (if j = i then 0 else p j) = 1 - p i := by
  have h : ∑ j, ((if j = i then 0 else p j) + (if j = i then p i else 0)) = ∑ j, p j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h]
  simpa [Finset.sum_add_distrib, hp.2, eq_sub_iff_add_eq] using h

/-- Singleton-versus-complement is a sufficient statistic for a point transition.
Coarse-grain and recover with explicit stochastic matrices. -/
theorem cost_point {α : Type} [Fintype α] {p : α → ℝ} (hp : IsLaw p)
    (i : α) (hi : 0 < p i) : A.cost (point i) p = A.atomScore (p i) := by
  classical
  let flag (j : α) : Bool := decide (j = i)
  let k (j : α) := point (flag j)
  have hpoint : push (point i) k = point true := by
    funext b
    cases b <;> simp [push, point, k, flag]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j = i <;> simp [h]
  have hobs : push p k = binary (p i) := by
    funext b
    cases b
    · simpa [push, k, point, flag, binary, apply_ite, mul_ite] using complement_sum hp i
    · simp [push, k, point, flag, binary, mul_ite]
  have hupper := A.contraction (point i) p k (point_law i) hp (point_dom hi.ne')
    (fun j => point_law (flag j))
  rw [hpoint, hobs] at hupper
  refine le_antisymm ?_ hupper
  let rem (j : α) := if p i = 1 then point i j else (if j = i then 0 else p j) / (1 - p i)
  have hrem : IsLaw rem := by
    by_cases h : p i = 1
    · simpa [rem,h] using point_law i
    · constructor
      · intro j
        simp only [rem, h, ↓reduceIte]
        exact div_nonneg (by split <;> simp [hp.1]) (sub_nonneg.mpr (coord_le_one hp i))
      · simp only [rem, h, ↓reduceIte, ← Finset.sum_div, complement_sum hp i]
        exact div_self (sub_ne_zero.mpr (Ne.symm h))
  let back (b : Bool) := if b then point i else rem
  have hback1 : push (point true) back = point i := by
    funext j
    simp [push, point, back]
  have hback2 : push (binary (p i)) back = p := by
    funext j
    simp only [push, Fintype.sum_bool, binary, back, Bool.false_eq_true, ↓reduceIte]
    by_cases he : p i = 1
    · have hz : ∀ j, (if j = i then 0 else p j) = 0 := by
        intro j
        have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => if j = i then 0 else p j) (fun j _ => by split <;> simp [hp.1])).mp
          ((complement_sum hp i).trans (by rw [he, sub_self])) j (Finset.mem_univ j)
        exact hh
      by_cases hj : j = i
      · simp [he,hj,point]
      · simpa [he, hj, point] using (show 0 = p j from (by simpa [hj] using (hz j).symm))
    · by_cases hj : j = i
      · simp [rem, he, hj, point]
      · simp [rem, he, hj, point, mul_div_cancel₀, sub_ne_zero.mpr (Ne.symm he)]
  have hlow := A.contraction (point true) (binary (p i)) back (point_law true)
    (binary_law ⟨hi.le,coord_le_one hp i⟩) (point_dom (by simpa [binary] using hi.ne'))
    (by intro b; cases b <;> simp [back, hrem, point_law])
  rwa [hback1, hback2] at hlow

private theorem atomScore_mul (x y : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) : A.atomScore (x*y) = A.atomScore x + A.atomScore y := by
  classical
  let p := joint (binary x) (fun _ => binary y)
  have hpx := binary_law ⟨hx.1.le,hx.2⟩
  have hpy := binary_law ⟨hy.1.le,hy.2⟩
  have hp : IsLaw p := joint_law hpx (fun _ => hpy)
  have he : joint (point true) (fun _ => point true) = point (true,true) := by
    funext a
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> simp [joint,point]
  have ht := A.chain (point true) (binary x) (fun _ => point true) (fun _ => binary y)
    (point_law _) hpx (fun _ => point_law _) (fun _ => hpy)
    (point_dom (by simpa [binary] using hx.1.ne'))
    (fun _ _ => point_dom (by simpa [binary] using hy.1.ne'))
  rw [he, cost_point A hp (true,true) (mul_pos hx.1 hy.1)] at ht
  simpa [p, joint, binary, Accounting.atomScore, point] using ht

/-- The score for observing one certainly specified atom depends logarithmically on
the reference mass of that atom. The constant is shared across all finite alphabets. -/
theorem cost_point_log {α : Type} [Fintype α] {p : α → ℝ} (hp : IsLaw p)
    (i : α) (hi : 0 < p i) :
    A.cost (point i) p = -Real.log (p i) * A.atomScore (Real.exp (-1)) := by
  rw [cost_point A hp i hi]
  apply point_score_log (fun x hx y hy => atomScore_mul A x y hx hy) _ _
    _ ⟨hi, coord_le_one hp i⟩
  · intro x hx
    by_cases h : point true = binary x
    · rw [Accounting.atomScore, h, A.self _ (binary_law ⟨hx.1.le,hx.2⟩)]
    · exact (A.positive _ _ (point_law _) (binary_law ⟨hx.1.le,hx.2⟩)
        (point_dom (i := true) hx.1.ne') h).le
  · have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    apply A.positive _ _ (point_law _) (binary_law ⟨(Real.exp_pos _).le, he.le⟩)
      (point_dom (i := true) (Real.exp_ne_zero _))
    intro h
    have hh := congrFun h true
    simp [point, binary] at hh
    linarith

/-- The diagonal experiment admits two chain decompositions. Comparing them
recovers the score of the entire transition from its point-mass scores. -/
theorem cost_from_points {α : Type} [Fintype α] {q p : α → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hs : Dominated q p) :
    A.cost q p = ∑ i, q i * (A.cost (point i) p - A.cost (point i) q) := by
  classical
  let d := joint q point
  let prod := joint p (fun _ => q)
  have hd : d ∘ Prod.swap = d := by
    funext ⟨i,j⟩
    by_cases h : i = j <;> simp [d, joint, point, h, Ne.symm]
  have hprod : prod ∘ Prod.swap = joint q (fun _ => p) := by
    funext ⟨i,j⟩
    simp [prod,joint,mul_comm]
  have hs' : Dominated d prod := by
    intro ⟨i,j⟩ h
    by_cases hij : j = i
    · subst j
      have hi : q i ≠ 0 := by simpa [d,joint,point] using h
      exact mul_ne_zero (hs i hi) hi
    · simp [d,joint,point,hij] at h
  have ht := A.swap d prod (joint_law hq (fun i => point_law i))
    (joint_law hp (fun _ => hq)) hs'
  rw [hd, hprod] at ht
  have h1 := A.chain q p point (fun _ => q) hq hp point_law (fun _ => hq)
    hs (fun i hi => point_dom hi)
  have h2 := A.chain q q point (fun _ => p) hq hq point_law (fun _ => hp)
    (fun _ hi => hi) (fun i hi => point_dom (hs i hi))
  rw [A.self q hq, zero_add] at h2
  change A.cost (joint q point) (joint q (fun _ => p)) = A.cost (joint q point) (joint p (fun _ => q)) at ht
  rw [h1, h2] at ht
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Positive scale is fixed by one binary reference experiment. This finite
classification allows zero final masses and zero reference masses under domination. -/
theorem accounting_determines_kl (A : Accounting) :
    ∃ c : ℝ, 0 < c ∧ ∀ {α : Type} [Fintype α] {q p : α → ℝ},
      IsLaw q → IsLaw p → Dominated q p → A.cost q p = c * kl q p := by
  classical
  refine ⟨A.atomScore (Real.exp (-1)), ?_, ?_⟩
  · have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    apply A.positive _ _ (point_law _) (binary_law ⟨(Real.exp_pos _).le, he.le⟩)
      (point_dom (i := true) (Real.exp_ne_zero _))
    intro h
    have hh := congrFun h true
    simp [point,binary] at hh
    linarith
  · intro α _ q p hq hp hs
    rw [cost_from_points A hq hp hs, kl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = 0
    · simp [hi]
    · have hqpos := lt_of_le_of_ne (hq.1 i) (Ne.symm hi)
      have hppos := lt_of_le_of_ne (hp.1 i) (Ne.symm (hs i hi))
      rw [cost_point_log A hp i hppos, cost_point_log A hq i hqpos, Real.log_div hi (hs i hi)]
      ring

/-- Concrete existence in the accounting class. Coupled with the characterization
this gives existence and uniqueness up to positive choice of information unit. -/
def klAccounting : Accounting where
  cost := kl
  self := fun p _ => kl_self p
  positive := fun _ _ hq hp hs hne => lt_of_le_of_ne (kl_nonneg hq hp hs)
    (Ne.symm (fun h => hne ((kl_eq_zero_iff hq hp hs).mp h)))
  swap := fun q p _ _ _ => kl_relabel (Equiv.prodComm _ _) q p
  chain := fun q p r s _ _ hr _ hs hrs => kl_chain q p r s hr hs hrs

/-- Data processing for the finite KL formula on its support domain. -/
theorem kl_data_processing {α β : Type} [Fintype α] [Fintype β]
    {q p : α → ℝ} {k : α → β → ℝ} (hq : IsLaw q) (hp : IsLaw p)
    (hk : ∀ i, IsLaw (k i)) (hs : Dominated q p) : kl (push q k) (push p k) ≤ kl q p :=
  klAccounting.contraction q p k hq hp hs hk

/-- Exact chain accounting specializes to addition on independent products. -/
theorem Accounting.product_add (A : Accounting) {α β : Type} [Fintype α] [Fintype β]
    {q p : α → ℝ} {r s : β → ℝ} (hq : IsLaw q) (hp : IsLaw p) (hr : IsLaw r) (hs : IsLaw s)
    (hqp : Dominated q p) (hrs : Dominated r s) :
    A.cost (joint q (fun _ => r)) (joint p (fun _ => s)) = A.cost q p + A.cost r s := by
  rw [A.chain _ _ _ _ hq hp (fun _ => hr) (fun _ => hs) hqp (fun _ _ => hrs),
    ← Finset.sum_mul, hq.2, one_mul]

/-- On positive interiors continuity follows from the characterization across
supported transitions. The topology here is the finite product of real coordinates. -/
theorem Accounting.continuousOn_interior (A : Accounting) {α : Type} [Fintype α] :
    ContinuousOn (fun z : (α → ℝ) × (α → ℝ) => A.cost z.1 z.2)
      {z | IsLaw z.1 ∧ IsLaw z.2 ∧ ∀ i, 0 < z.1 i ∧ 0 < z.2 i} := by
  obtain ⟨c, _, hform⟩ := accounting_determines_kl A
  apply ContinuousOn.congr (f := fun z : (α → ℝ) × (α → ℝ) => c * kl z.1 z.2) ?_ ?_
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.mul
    refine tendsto_finsetSum Finset.univ (fun i _ => ?_)
    have hq : ContinuousAt (fun z : (α → ℝ) × (α → ℝ) => z.1 i) z := by fun_prop
    have hp : ContinuousAt (fun z : (α → ℝ) × (α → ℝ) => z.2 i) z := by fun_prop
    exact hq.mul ((hq.div hp (hz.2.2 i).2.ne').log (div_ne_zero (hz.2.2 i).1.ne' (hz.2.2 i).2.ne'))
  · intro z hz
    exact hform hz.1 hz.2.1 (fun i _ => (hz.2.2 i).2.ne')

end Foundation.Information
