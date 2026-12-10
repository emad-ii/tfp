import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Strict interval compositions in Theorem 9.5 of Intelligent Epistemology. -/
namespace Foundation.IntervalProduct

open Set Filter
open scoped Topology

/-- The hypotheses of the strict associative operation theorem. On a real closed
interval the order, topology and endpoints are the usual ones. Commutativity and
left absorption are consequences. -/
structure Law (I : Type*) [CompleteLinearOrder I] [TopologicalSpace I] where
  op : I → I → I
  continuous : Continuous (fun p : I × I => op p.1 p.2)
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  right_unit : ∀ x, op x ⊤ = x
  left_unit : ∀ x, op ⊤ x = x
  right_zero : ∀ x, op x ⊥ = ⊥
  left_strict : ∀ {y}, ⊥ < y → StrictMono (fun x => op x y)
  right_strict : ∀ {x}, ⊥ < x → StrictMono (op x)

namespace Law

variable {I : Type*} [CompleteLinearOrder I] [TopologicalSpace I] (L : Law I)

theorem left_zero (y : I) : L.op ⊥ y = ⊥ := by
  by_contra h
  have hp : ⊥ < L.op ⊥ y := bot_lt_iff_ne_bot.mpr h
  have ht : ⊥ < (⊤ : I) := hp.trans_le le_top
  have bad := L.left_strict hp ht
  dsimp at bad
  rw [← L.assoc, L.right_zero, L.left_unit] at bad
  exact (lt_irrefl _) bad

theorem left_mono (y : I) : Monotone (fun x => L.op x y) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with he | hp
  · subst y; intro a b hab; simp [L.right_zero]
  · exact (L.left_strict hp).monotone

theorem right_mono (x : I) : Monotone (L.op x) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with he | hp
  · subst x; intro a b hab; simp [L.left_zero]
  · exact (L.right_strict hp).monotone

theorem pos_product {x y : I} (hx : ⊥ < x) (hy : ⊥ < y) : ⊥ < L.op x y := by
  simpa [L.right_zero] using L.right_strict hx hy

/-- Powers use a single element. Their laws require associativity only. -/
def power (x : I) (n : ℕ) : I := Nat.rec ⊤ (fun _ r => L.op r x) n

@[simp] theorem power_zero (x : I) : L.power x 0 = ⊤ := rfl
theorem power_succ (x : I) (n : ℕ) : L.power x (n+1) = L.op (L.power x n) x := rfl
@[simp] theorem power_one (x : I) : L.power x 1 = x := L.left_unit x

theorem power_add (x : I) (m n : ℕ) : L.power x (m+n) = L.op (L.power x m) (L.power x n) := by
  induction n with
  | zero => simp [L.right_unit]
  | succ n ih => rw [Nat.add_succ, L.power_succ, ih, L.power_succ x n, L.assoc]

theorem power_mul (x : I) (m n : ℕ) : L.power x (m*n) = L.power (L.power x m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, L.power_add, ih, L.power_succ]

@[simp] theorem power_top (n : ℕ) : L.power ⊤ n = (⊤ : I) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L.power_succ, L.right_unit, ih]

theorem power_bot (n : ℕ) : L.power ⊥ (n+1) = (⊥ : I) := L.right_zero _

theorem power_pos [Nontrivial I] {x : I} (hx : ⊥ < x) (n : ℕ) : ⊥ < L.power x n := by
  induction n with
  | zero => exact bot_lt_top
  | succ n ih => exact L.pos_product ih hx

theorem antitone_power (x : I) : Antitone (L.power x) :=
  antitone_nat_of_succ_le (fun n => by simpa [L.power_succ, L.right_unit] using
    (L.right_mono (L.power x n) (show x ≤ ⊤ from le_top)))

theorem strictAnti_power [Nontrivial I] {x : I} (hx : ⊥ < x) (hx' : x < ⊤) :
    StrictAnti (L.power x) :=
  strictAnti_nat_of_succ_lt (fun n => by simpa [L.power_succ, L.right_unit] using
    (L.right_strict (L.power_pos hx n) hx'))

theorem strictMono_power [Nontrivial I] (n : ℕ) : StrictMono (fun x => L.power x (n+1)) := by
  induction n with
  | zero => intro x y h; simpa using h
  | succ n ih =>
    intro x y h
    change L.op (L.power x (n+1)) x < L.op (L.power y (n+1)) y
    exact ((L.left_mono x) (ih h).le).trans_lt
      (L.right_strict (L.power_pos (bot_le.trans_lt h) (n+1)) h)

theorem continuous_power (n : ℕ) : Continuous (fun x => L.power x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact L.continuous.comp (ih.prodMk continuous_id)

variable [OrderTopology I]

theorem powers_tendsto_bot {x : I} (hx : x < ⊤) : Tendsto (L.power x) atTop (𝓝 ⊥) := by
  let l := ⨅ n, L.power x n
  have hl : Tendsto (L.power x) atTop (𝓝 l) := tendsto_atTop_iInf (L.antitone_power x)
  have shifted : Tendsto (fun n => L.power x (n+1)) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat 1).mpr hl
  have next : Tendsto (fun n => L.op (L.power x n) x) atTop (𝓝 (L.op l x)) :=
    (L.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt.tendsto.comp hl
  have fixed : L.op l x = l := tendsto_nhds_unique next shifted
  suffices e : l = ⊥ by rwa [← e]
  by_contra h
  have smaller := L.right_strict (bot_lt_iff_ne_bot.mpr h) hx
  rw [L.right_unit, fixed] at smaller
  exact (lt_irrefl _) smaller

variable [PreconnectedSpace I] [Nontrivial I]

theorem unique_root (n : ℕ) (x : I) : ∃! r, L.power r (n+1) = x := by
  have epi := intermediate_value_univ (⊥ : I) ⊤ (L.continuous_power (n+1))
  have hx : x ∈ Icc (L.power ⊥ (n+1)) (L.power ⊤ (n+1)) := by simp [L.power_bot]
  obtain ⟨r, hr⟩ := epi hx
  exact ⟨r, hr, fun s hs => (L.strictMono_power n).injective (hs.trans hr.symm)⟩

noncomputable def root (x : I) (n : ℕ) : I := (L.unique_root n x).exists.choose

@[simp] theorem root_spec (x : I) (n : ℕ) : L.power (L.root x n) (n+1) = x :=
  (L.unique_root n x).exists.choose_spec

theorem root_pos {x : I} (hx : ⊥ < x) (n : ℕ) : ⊥ < L.root x n :=
  (L.strictMono_power n).lt_iff_lt.mp (by simpa [L.power_bot] using hx)

theorem root_lt_top {x : I} (hx : x < ⊤) (n : ℕ) : L.root x n < ⊤ :=
  (L.strictMono_power n).lt_iff_lt.mp (by simpa using hx)

theorem roots_tendsto_top {x : I} (hx : ⊥ < x) : Tendsto (L.root x) atTop (𝓝 ⊤) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h := (tendsto_order.mp (L.powers_tendsto_bot hb)).2 x hx
    have hs := (tendsto_add_atTop_nat 1).eventually h
    filter_upwards [hs] with n hn
    exact (L.strictMono_power n).lt_iff_lt.mp (by simpa using hn)
  · intro b hb; exact (not_top_lt hb).elim

/-- Pair `(m,n)` denotes exponent `m/(n+1)`. Redundant presentations are intentional. -/
noncomputable def mark (a : I) (p : ℕ × ℕ) : I := L.power (L.root a p.2) p.1

/-- No commutativity assumption enters the density argument. Once a root is sufficiently
near the top, the first power below the upper endpoint still exceeds the lower one. -/
theorem marks_between {a : I} (ha : ⊥ < a) (ha' : a < ⊤) {x y : I} (hxy : x < y) :
    ∃ p : ℕ × ℕ, x < L.mark a p ∧ L.mark a p < y := by
  classical
  have hcont : Continuous (L.op y) := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hlim := hcont.continuousAt.tendsto.comp (L.roots_tendsto_top ha)
  rw [L.right_unit] at hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).1 x hxy).exists
  let r := L.root a n
  have hpow := L.powers_tendsto_bot (L.root_lt_top ha' n)
  have ex := ((tendsto_order.mp hpow).2 y (bot_le.trans_lt hxy)).exists
  let k := Nat.find ex
  have hk : L.power r k < y := Nat.find_spec ex
  have hpos : 0 < k := by
    by_contra! e
    have ek : k = 0 := Nat.eq_zero_of_le_zero e
    rw [ek, L.power_zero] at hk
    exact (not_top_lt hk)
  have prev := Nat.find_min ex (show k-1 < k by omega)
  have hprev : y ≤ L.power r (k-1) := le_of_not_gt prev
  refine ⟨(k,n), ?_, hk⟩
  change x < L.power r k
  calc
    x < L.op y r := hn
    _ ≤ L.op (L.power r (k-1)) r := L.left_mono r hprev
    _ = L.power r k := by rw [← L.power_succ, show k-1+1 = k by omega]

theorem dense_marks {a : I} (ha : ⊥ < a) (ha' : a < ⊤) : DenseRange (L.mark a) :=
  dense_of_exists_between fun _ _ h => by
    obtain ⟨p,hp⟩ := L.marks_between ha ha' h
    exact ⟨_, ⟨p,rfl⟩, hp⟩

private def common (n m : ℕ) : ℕ := n*m+n+m

private theorem root_common (a : I) (n m : ℕ) :
    L.root a n = L.power (L.root a (common n m)) (m+1) := by
  apply (L.strictMono_power n).injective
  dsimp only
  rw [L.root_spec, ← L.power_mul, show (m+1)*(n+1) = common n m + 1 by unfold common; ring,
    L.root_spec]

private theorem root_common' (a : I) (n m : ℕ) :
    L.root a m = L.power (L.root a (common n m)) (n+1) := by
  simpa only [show common m n = common n m by unfold common; ring] using L.root_common a m n

/-- The order of markers depends only on their rational exponent. -/
theorem mark_le_iff {a : I} (ha : ⊥ < a) (ha' : a < ⊤) (p q : ℕ × ℕ) :
    L.mark a p ≤ L.mark a q ↔ (p.2+1)*q.1 ≤ (q.2+1)*p.1 := by
  change L.power (L.root a p.2) p.1 ≤ L.power (L.root a q.2) q.1 ↔ _
  conv_lhs =>
    lhs
    rw [L.root_common a p.2 q.2, ← L.power_mul]
  conv_lhs =>
    rhs
    rw [L.root_common' a p.2 q.2, ← L.power_mul]
  exact (L.strictAnti_power (L.root_pos ha _) (L.root_lt_top ha' _)).le_iff_ge

/-- An explicit common denominator for the product of two rational powers. -/
def sumIndex (p q : ℕ × ℕ) : ℕ × ℕ :=
  ((q.2+1)*p.1 + (p.2+1)*q.1, common p.2 q.2)

theorem mark_add (a : I) (p q : ℕ × ℕ) :
    L.op (L.mark a p) (L.mark a q) = L.mark a (sumIndex p q) := by
  change L.op (L.power (L.root a p.2) p.1) (L.power (L.root a q.2) q.1) = _
  conv_lhs =>
    lhs
    rw [L.root_common a p.2 q.2, ← L.power_mul]
  conv_lhs =>
    rhs
    rw [L.root_common' a p.2 q.2, ← L.power_mul]
  exact (L.power_add _ _ _).symm

end Law
section Transfer

variable {I J A : Type*} [CompleteLinearOrder I] [CompleteLinearOrder J]

/-- Extend a correspondence of rational powers to their ambient intervals by a cut. -/
private noncomputable def transfer (u : A → I) (v : A → J) : I →o J where
  toFun x := sSup {y | ∃ p, u p ≤ x ∧ y = v p}
  monotone' := by
    intro a b h
    apply sSup_le_sSup
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,hp.trans h,rfl⟩

private theorem transfer_grid {u : A → I} {v : A → J}
    (h : ∀ p q, u p ≤ u q → v p ≤ v q) (p : A) : transfer u v (u p) = v p := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨q,hq,rfl⟩
    exact h _ _ hq
  · exact le_sSup ⟨p,le_rfl,rfl⟩

variable [TopologicalSpace I] [OrderTopology I] [TopologicalSpace J] [OrderTopology J]

private theorem continuous_transfer [DenselyOrdered J] {u : A → I} {v : A → J}
    (h : ∀ p q, u p ≤ u q → v p ≤ v q) (dv : DenseRange v) : Continuous (transfer u v) := by
  apply (transfer u v).monotone.continuous_of_denseRange
  apply Dense.mono _ dv
  rintro _ ⟨p,rfl⟩
  exact ⟨u p, transfer_grid h p⟩

/-- Extend an order-preserving correspondence on dense grids to an order isomorphism. -/
private theorem dense_grid_iso [DenselyOrdered I] [DenselyOrdered J] {u : A → I} {v : A → J}
    (du : DenseRange u) (dv : DenseRange v) (ord : ∀ p q, u p ≤ u q ↔ v p ≤ v q) :
    ∃ e : I ≃o J, ∀ p, e (u p) = v p := by
  have huv := fun p q => (ord p q).mp
  have hvu := fun p q => (ord p q).mpr
  have hf := continuous_transfer huv dv
  have hg := continuous_transfer hvu du
  refine ⟨OrderIso.ofHomInv (transfer u v) (transfer v u) ?_ ?_, transfer_grid huv⟩
  · ext y
    change transfer u v (transfer v u y) = y
    refine dv.induction_on y (isClosed_eq (hf.comp hg) continuous_id) ?_
    intro p
    rw [transfer_grid hvu, transfer_grid huv]
  · ext x
    change transfer v u (transfer u v x) = x
    refine du.induction_on x (isClosed_eq (hg.comp hf) continuous_id) ?_
    intro p
    rw [transfer_grid huv, transfer_grid hvu]

end Transfer

/-- The ordinary product is a model on the real unit interval. -/
def ordinaryProduct : Law unitInterval where
  op := (· * ·)
  continuous := continuous_fst.mul continuous_snd
  assoc := mul_assoc
  right_unit := mul_one
  left_unit := one_mul
  right_zero := mul_zero
  left_strict := fun {y} hy {a b} hab =>
    (show a.val * y.val < b.val * y.val from mul_lt_mul_of_pos_right hab hy)
  right_strict := fun {x} hx {a b} hab =>
    (show x.val * a.val < x.val * b.val from mul_lt_mul_of_pos_left hab hx)

namespace Law

variable {I : Type*} [CompleteLinearOrder I] [TopologicalSpace I] [OrderTopology I]
  [PreconnectedSpace I] [DenselyOrdered I] [Nontrivial I] (L : Law I)

/-- The corrected strict associative representation theorem. It yields an increasing
bijection, continuous in both directions, preserving bottom and top. The countable
grid uses natural roots and powers; its real labels are obtained by taking the same
roots and powers of an ordinary real number between zero and one. -/
theorem multiplicative_representation :
    ∃ g : I ≃o unitInterval, Continuous g ∧ g ⊥ = 0 ∧ g ⊤ = 1 ∧
      ∀ x y, g (L.op x y) = g x * g y := by
  obtain ⟨a,ha,ha'⟩ := exists_between (bot_lt_top : (⊥ : I) < ⊤)
  obtain ⟨b,hb,hb'⟩ := exists_between (bot_lt_top : (⊥ : unitInterval) < ⊤)
  let K := ordinaryProduct
  have du := L.dense_marks ha ha'
  have dv := K.dense_marks hb hb'
  obtain ⟨g,hg⟩ := dense_grid_iso du dv (fun p q =>
    (L.mark_le_iff ha ha' p q).trans (K.mark_le_iff hb hb' p q).symm)
  refine ⟨g,g.continuous,g.map_bot,g.map_top,?_⟩
  intro x y
  refine du.induction_on₂ (p := fun u v => g (L.op u v) = g u * g v)
    (isClosed_eq (g.continuous.comp L.continuous)
      ((g.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd))) ?_ x y
  intro p q
  rw [L.mark_add, hg, hg, hg]
  exact (K.mark_add b p q).symm

/-- Commutativity follows from the representation. -/
theorem commutative (x y : I) : L.op x y = L.op y x := by
  obtain ⟨g, _, _, _, h⟩ := L.multiplicative_representation
  exact g.injective (by rw [h, h, mul_comm])

/-- On every nondegenerate real closed interval, the product of regraduated coordinates
pulls back to the original operation (Theorem 9.5). -/
theorem real_interval_product {b t : ℝ} (hbt : b < t) :
    letI : Fact (b ≤ t) := ⟨hbt.le⟩
    ∀ F : Law (Icc b t), ∃ g : Icc b t ≃o unitInterval, Continuous g ∧
      g ⊥ = 0 ∧ g ⊤ = 1 ∧ ∀ x y, F.op x y = g.symm (g x * g y) := by
  let _ : Fact (b ≤ t) := ⟨hbt.le⟩
  let _ : Nontrivial (Icc b t) := nontrivial_of_lt (⊥ : Icc b t) ⊤ hbt
  intro F
  obtain ⟨g,hc,h0,h1,he⟩ := F.multiplicative_representation
  exact ⟨g,hc,h0,h1,fun x y => g.injective (by rw [he, g.apply_symm_apply])⟩

end Law
end Foundation.IntervalProduct
