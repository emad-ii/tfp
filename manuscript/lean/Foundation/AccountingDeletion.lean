import Foundation.InformationCharacterization

/-! # Which clauses of finite accounting are necessary?
These witnesses delete exactly one field each. They do not assert that
every field is independent of all remaining fields. -/

noncomputable section
open Foundation.Information
open scoped BigOperators
namespace Foundation.AccountingDeletion

/-- Retain positivity, swap and exact chain, but omit zero self-cost. -/
structure WithoutSelf where
  cost : {α : Type} → [Fintype α] → (α → ℝ) → (α → ℝ) → ℝ
  positive : ∀ {α : Type} [Fintype α] (q p : α → ℝ), IsLaw q → IsLaw p →
    Dominated q p → q ≠ p → 0 < cost q p
  swap : ∀ {α β : Type} [Fintype α] [Fintype β] (q p : α × β → ℝ),
    IsLaw q → IsLaw p → Dominated q p →
    cost (q ∘ Prod.swap) (p ∘ Prod.swap) = cost q p
  chain : ∀ {α β : Type} [Fintype α] [Fintype β] (q p : α → ℝ) (r s : α → β → ℝ),
    IsLaw q → IsLaw p → (∀ i, IsLaw (r i)) → (∀ i, IsLaw (s i)) →
    Dominated q p → (∀ i, q i ≠ 0 → Dominated (r i) (s i)) →
    cost (joint q r) (joint p s) = cost q p + ∑ i, q i * cost (r i) (s i)

/-- Retain zero self-cost, swap and exact chain, but omit strict positivity. -/
structure WithoutPositive where
  cost : {α : Type} → [Fintype α] → (α → ℝ) → (α → ℝ) → ℝ
  self : ∀ {α : Type} [Fintype α] (p : α → ℝ), IsLaw p → cost p p = 0
  swap : ∀ {α β : Type} [Fintype α] [Fintype β] (q p : α × β → ℝ),
    IsLaw q → IsLaw p → Dominated q p →
    cost (q ∘ Prod.swap) (p ∘ Prod.swap) = cost q p
  chain : ∀ {α β : Type} [Fintype α] [Fintype β] (q p : α → ℝ) (r s : α → β → ℝ),
    IsLaw q → IsLaw p → (∀ i, IsLaw (r i)) → (∀ i, IsLaw (s i)) →
    Dominated q p → (∀ i, q i ≠ 0 → Dominated (r i) (s i)) →
    cost (joint q r) (joint p s) = cost q p + ∑ i, q i * cost (r i) (s i)

private theorem law_nonempty {α : Type} [Fintype α] {q : α → ℝ} (hq : IsLaw q) : Nonempty α := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    have he := hq.2
    simp at he
  | inr h => exact h

private theorem distinct_laws_card {α : Type} [Fintype α] {q p : α → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hne : q ≠ p) : 1 < Fintype.card α := by
  classical
  by_contra! h
  have hs := Fintype.card_le_one_iff.mp h
  apply hne
  funext i
  have hsum (f : α → ℝ) : ∑ j, f j = f i :=
    Finset.sum_eq_single i (fun j _ hj => (hj (hs j i)).elim)
      (fun h => (h (Finset.mem_univ i)).elim)
  exact ((hsum q).symm.trans hq.2).trans ((hsum p).symm.trans hp.2).symm

/-- The extra logarithmic alphabet cost composes under products, while
introducing a nonzero cost for the unchanged state. -/
def offsetCost {α : Type} [Fintype α] (q p : α → ℝ) : ℝ :=
  kl q p + Real.log (Fintype.card α : ℝ)

def offsetWithoutSelf : WithoutSelf where
  cost := offsetCost
  positive := by
    intro α _ q p hq hp hs hne
    have h : 1 < (Fintype.card α : ℝ) := by exact_mod_cast distinct_laws_card hq hp hne
    exact add_pos_of_nonneg_of_pos (kl_nonneg hq hp hs) (Real.log_pos h)
  swap := by
    intro α β _ _ q p _ _ _
    have h := kl_relabel (Equiv.prodComm β α) q p
    change kl (q ∘ Prod.swap) (p ∘ Prod.swap) = kl q p at h
    simp [offsetCost,h,Fintype.card_prod,mul_comm]
  chain := by
    intro α β _ _ q p r s hq _ hr _ hqp hrs
    obtain ⟨i⟩ := law_nonempty hq
    have := law_nonempty hq
    have := law_nonempty (hr i)
    have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold offsetCost
    rw [show joint q r = (fun a : α × β => q a.1 * r a.1 a.2) from rfl,
      show joint p s = (fun a : α × β => p a.1 * s a.1 a.2) from rfl,
      kl_chain q p r s hr hqp hrs, Fintype.card_prod, Nat.cast_mul, Real.log_mul hα hβ]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hq.2, one_mul]
    ring

def zeroWithoutPositive : WithoutPositive where
  cost := fun _ _ => 0
  self := by intros; rfl
  swap := by intros; rfl
  chain := by intros; simp

theorem removing_self_allows_nonzero_baseline :
    IsLaw (uniform Bool) ∧ 0 < offsetWithoutSelf.cost (uniform Bool) (uniform Bool) := by
  refine ⟨uniform_isLaw,?_⟩
  change 0 < offsetCost (uniform Bool) (uniform Bool)
  rw [offsetCost,kl_self,zero_add]
  apply Real.log_pos
  norm_num

theorem removing_positivity_allows_zero_change :
    let q := point true
    let p := uniform Bool
    IsLaw q ∧ IsLaw p ∧ Dominated q p ∧ q ≠ p ∧ zeroWithoutPositive.cost q p = 0 := by
  refine ⟨point_law _,uniform_isLaw,fun _ _ => ?_,fun h => ?_,rfl⟩
  · norm_num [uniform]
  · have he := congrFun h true
    norm_num [point,uniform] at he

#print axioms offsetWithoutSelf
#print axioms zeroWithoutPositive
#print axioms removing_self_allows_nonzero_baseline
#print axioms removing_positivity_allows_zero_change

end Foundation.AccountingDeletion
