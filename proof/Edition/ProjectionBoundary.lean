import Edition.Constraints
import Edition.Order
set_option genInjectivity false

namespace Edition.ProjectionBoundary
open Edition.Constraints
universe u
variable {K : Type u} {G : Geometry K}
theorem separate_zero_half (G : Geometry K) (half : K) (halfPos : G.lt G.zero half)
    (cotrans : ∀ {a b : K}, G.lt a b → ∀ x, G.lt a x ∨ G.lt x b) :
    ∀ x, (x ≠ G.zero) ∨ (x ≠ half) := by
  intro x
  cases cotrans halfPos x with
  | inl h => exact Or.inl (fun e => G.irrefl _ (e ▸ h))
  | inr h => exact Or.inr (fun e => G.irrefl _ (e ▸ h))

def atoms : List Bool := [false, true]

def coordinate (S : ScalarTopology G) : LinearTest S atoms where
  value q := q false
  add _ _ := rfl
  scale _ _ := rfl
  continuous _q U h := ⟨fun q => U (q false), .coord false (.head _) U h, fun _ t => t⟩

-- A proof of P indexes the bound q(false) <= 0. This adds no choice.
inductive Index (P : Prop) : Type where
  | active : P → Index P

def gate (S : ScalarTopology G) (P : Prop) (q : Bool → K) : Prop :=
  Feasible (fun _ : Index P => coordinate S) (fun _ => G.zero) q

theorem gate_iff (S : ScalarTopology G) (P : Prop) (q : Bool → K) :
    gate S P q ↔ Simplex G atoms q ∧ (P → q false = G.zero) := by
  constructor
  · intro h
    refine ⟨h.1, fun p => G.tight ?_ ?_⟩
    · exact fun t => G.incompatible t (h.1.1 false (.head _))
    · exact fun t => G.incompatible t (h.2 (.active p))
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    cases i with
    | active p => change G.le (q false) G.zero
                  rw [h.2 p]; exact G.le_refl G.zero

theorem gate_closed (S : ScalarTopology G) (P : Prop) {q : Bool → K}
    (h : Adherent S atoms (gate S P) q) : gate S P q :=
  feasible_at_closure S atoms _ _ h

theorem gate_convex (S : ScalarTopology G) (P : Prop) {q r : Bool → K} {a b : K}
    (ha : G.le G.zero a) (hb : G.le G.zero b) (ab : G.add a b = G.one)
    (hq : gate S P q) (hr : gate S P r) : gate S P (mix G a b q r) :=
  feasible_mixture _ _ ha hb ab hq hr

def anchor (G : Geometry K) : Bool → K
  | false => G.zero
  | true => G.one

def uniform (h : K) (_ : Bool) : K := h

theorem anchor_feasible (S : ScalarTopology G) (P : Prop) : gate S P (anchor G) := by
  apply (gate_iff S P _).2
  refine ⟨⟨?_,?_⟩,fun _ => rfl⟩
  · intro b _
    cases b
    · exact G.le_refl G.zero
    · exact G.weak G.one_pos
  · change G.add G.zero (G.add G.one G.zero) = G.one
    rw [G.add_comm G.one G.zero, G.zero_add, G.zero_add]

theorem uniform_simplex (h : K) (hp : G.le G.zero h) (hs : G.add h h = G.one) :
    Simplex G atoms (uniform h) := by
  refine ⟨fun _ _ => hp, ?_⟩
  change G.add h (G.add h G.zero) = G.one
  rw [G.add_comm h G.zero, G.zero_add, hs]

/-- In the real instantiation, middle locates a coordinate between 0 and 1/2.
The score field is the independently proved equality case of Gibbs for
the uniform reference. No decision about P is supplied. -/
theorem minimum_entails_weak_excluded_middle (S : ScalarTopology G) (P : Prop)
    (half : K) (hp : G.le G.zero half) (hs : G.add half half = G.one)
    (middle : ∀ x, (x ≠ G.zero) ∨ (x ≠ half))
    (score : (Bool → K) → K)
    (gibbsEq : ∀ q, Simplex G atoms q →
      G.le (score q) (score (uniform half)) → q false = half)
    (h : ∃ q, Edition.Order.Best G.le (gate S P) score q) :
    (¬ P) ∨ (¬ ¬ P) := by
  obtain ⟨q, hq, hm⟩ := h
  have hqs := (gate_iff S P q).1 hq
  cases middle (q false) with
  | inl nz => exact Or.inl (fun p => nz (hqs.2 p))
  | inr nh =>
      refine Or.inr (fun np => nh (gibbsEq q hqs.1 (hm (uniform half) ?_)))
      apply (gate_iff S P _).2
      exact ⟨uniform_simplex half hp hs, fun p => False.elim (np p)⟩

theorem stable_scalar_equality (G : Geometry K) {a b : K} (h : ¬ ¬ a = b) : a = b := by
  apply G.tight
  · intro l
    exact h (fun e => G.irrefl _ (e ▸ l))
  · intro l
    exact h (fun e => G.irrefl _ (e ▸ l))

theorem anchor_pointwise {q : Bool → K} (hs : Simplex G atoms q)
    (zero : q false = G.zero) : ∀ b, q b = anchor G b := by
  intro b
  cases b
  · exact zero
  · have norm := hs.2
    change G.add (q false) (G.add (q true) G.zero) = G.one at norm
    rw [zero, G.zero_add, G.add_comm (q true) G.zero, G.zero_add] at norm
    exact norm

theorem closed_gate_attainment_iff_weak_excluded_middle (S : ScalarTopology G) (P : Prop)
    (half : K) (hp : G.le G.zero half) (hs : G.add half half = G.one)
    (middle : ∀ x, (x ≠ G.zero) ∨ (x ≠ half))
    (score : (Bool → K) → K)
    (scoreCongr : ∀ q r, (∀ b, q b = r b) → score q = score r)
    (gibbs : ∀ q, Simplex G atoms q → G.le (score (uniform half)) (score q))
    (gibbsEq : ∀ q, Simplex G atoms q →
      G.le (score q) (score (uniform half)) → q false = half) :
    (∃ q, Edition.Order.Best G.le (gate S P) score q) ↔ (¬ P) ∨ (¬ ¬ P) := by
  refine ⟨minimum_entails_weak_excluded_middle S P half hp hs middle score gibbsEq, ?_⟩
  intro d
  cases d with
  | inl np =>
      refine ⟨uniform half, (gate_iff S P _).2 ⟨uniform_simplex half hp hs,
        fun p => False.elim (np p)⟩, fun q h => gibbs q ((gate_iff S P q).1 h).1⟩
  | inr nnp =>
      refine ⟨anchor G, anchor_feasible S P, fun q h => ?_⟩
      have hf := (gate_iff S P q).1 h
      have e : q false = G.zero :=
        stable_scalar_equality G (fun nz => nnp (fun p => nz (hf.2 p)))
      rw [scoreCongr q (anchor G) (anchor_pointwise hf.1 e)]
      exact G.le_refl _

theorem located_order_attainment_iff_weak_excluded_middle (S : ScalarTopology G) (P : Prop)
    (half : K) (hp : G.lt G.zero half) (hs : G.add half half = G.one)
    (cotrans : ∀ {a b : K}, G.lt a b → ∀ x, G.lt a x ∨ G.lt x b)
    (score : (Bool → K) → K)
    (scoreCongr : ∀ q r, (∀ b, q b = r b) → score q = score r)
    (gibbs : ∀ q, Simplex G atoms q → G.le (score (uniform half)) (score q))
    (gibbsEq : ∀ q, Simplex G atoms q →
      G.le (score q) (score (uniform half)) → q false = half) :
    (∃ q, Edition.Order.Best G.le (gate S P) score q) ↔ (¬ P) ∨ (¬ ¬ P) :=
  closed_gate_attainment_iff_weak_excluded_middle S P half (G.weak hp) hs
    (separate_zero_half G half hp cotrans) score scoreCongr gibbs gibbsEq

/-- One concrete linear equality already realizes the gate where a
coefficient naturally encodes the presence of a positive digit. -/
theorem linear_gate_iff (S : ScalarTopology G) (P : Prop) (a : K)
    (detect : P → a ≠ G.zero) (allzero : (¬ P) → a = G.zero)
    (noZero : ∀ {x y}, x ≠ G.zero → y ≠ G.zero → G.mul x y ≠ G.zero)
    (q : Bool → K) :
    (Simplex G atoms q ∧ G.mul a (q false) = G.zero) ↔ gate S P q := by
  constructor
  · intro h
    apply (gate_iff S P q).2
    refine ⟨h.1, fun p => stable_scalar_equality G ?_⟩
    exact fun nz => noZero (detect p) nz h.2
  · intro hg
    have h := (gate_iff S P q).1 hg
    refine ⟨h.1, stable_scalar_equality G ?_⟩
    intro ne
    have np : ¬ P := by
      intro p
      apply ne
      rw [h.2 p, G.mul_zero]
    apply ne
    rw [allzero np, G.mul_comm G.zero, G.mul_zero]

theorem single_linear_constraint_entails_WLPO (S : ScalarTopology G)
    (b : Nat → Bool) (a : K)
    (detect : (∃ n, b n = true) → a ≠ G.zero)
    (allzero : (∀ n, b n = false) → a = G.zero)
    (noZero : ∀ {x y}, x ≠ G.zero → y ≠ G.zero → G.mul x y ≠ G.zero)
    (half : K) (hp : G.lt G.zero half) (hs : G.add half half = G.one)
    (cotrans : ∀ {x y : K}, G.lt x y → ∀ t, G.lt x t ∨ G.lt t y)
    (score : (Bool → K) → K)
    (gibbsEq : ∀ q, Simplex G atoms q →
      G.le (score q) (score (uniform half)) → q false = half)
    (opt : ∃ q, Edition.Order.Best G.le
      (fun r => Simplex G atoms r ∧ G.mul a (r false) = G.zero) score q) :
    (∀ n, b n = false) ∨ ¬ (∀ n, b n = false) := by
  let P := ∃ n, b n = true
  have zeros (np : ¬ P) (n : Nat) : b n = false := by
    cases hn : b n with
    | false => rfl
    | true => exact False.elim (np ⟨n,hn⟩)
  have gateEquiv (q : Bool → K) :=
    linear_gate_iff S P a detect (fun h => allzero (zeros h)) noZero q
  obtain ⟨q,hq,hmin⟩ := opt
  have gopt : ∃ q, Edition.Order.Best G.le (gate S P) score q :=
    ⟨q,(gateEquiv q).1 hq,fun r hr => hmin r ((gateEquiv r).2 hr)⟩
  have disj := minimum_entails_weak_excluded_middle S P half (G.weak hp) hs
    (separate_zero_half G half hp cotrans) score gibbsEq gopt
  cases disj with
  | inl np => exact Or.inl (zeros np)
  | inr nnp =>
      exact Or.inr (fun all => nnp (fun ⟨n,hn⟩ => Bool.noConfusion ((all n).symm.trans hn)))

end Edition.ProjectionBoundary
#print axioms Edition.ProjectionBoundary.gate_iff
#print axioms Edition.ProjectionBoundary.gate_closed
#print axioms Edition.ProjectionBoundary.gate_convex
#print axioms Edition.ProjectionBoundary.anchor_feasible
#print axioms Edition.ProjectionBoundary.minimum_entails_weak_excluded_middle
#print axioms Edition.ProjectionBoundary.closed_gate_attainment_iff_weak_excluded_middle
#print axioms Edition.ProjectionBoundary.located_order_attainment_iff_weak_excluded_middle
#print axioms Edition.ProjectionBoundary.linear_gate_iff
#print axioms Edition.ProjectionBoundary.single_linear_constraint_entails_WLPO
