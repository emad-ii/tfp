import Edition.Cauchy
import Edition.Optimization

set_option genInjectivity false

/-! Mixtures and closure of the finite simplex and arbitrary families of
continuous linear inequalities. Topological closure is phrased directly
by adherent points using finite intersections of coordinate neighborhoods. -/
namespace Edition.Constraints
universe u v w t

/-- Ordinary arithmetic and order properties needed in addition to the
edition's existing scalar presentation. No geometric property of any
feasible set or linear functional is a scalar field. -/
structure Geometry (K : Type u) extends Cauchy.Scalar K where
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_zero : ∀ x, mul x zero = zero
  monotone_mul : ∀ {a x y}, le zero a → le x y → le (mul a x) (mul a y)
  closed_order : ∀ {x y}, (¬ lt y x) → le x y
  intermediate : ∀ {x y}, lt x y → ∃ m, lt x m ∧ lt m y

variable {K : Type u} {X : Type v} {J : Type w}

/-- A neighborhood of x contains x. Strict lower and upper rays are
neighborhoods where their bounds hold. Addition and multiplication by a
fixed coefficient are continuous, specified by inverse-image boxes. -/
structure ScalarTopology (G : Geometry K) extends Probability.Neighborhoods K where
  contains : ∀ {x U}, near x U → U x
  lower : ∀ {a x}, G.lt a x → near x (G.lt a)
  upper : ∀ {a x}, G.lt x a → near x (fun z => G.lt z a)
  addBox : ∀ {x y U}, near (G.add x y) U →
    ∃ V W, near x V ∧ near y W ∧ ∀ a b, V a → W b → U (G.add a b)
  scaleBox : ∀ {c x U}, near (G.mul c x) U →
    ∃ V, near x V ∧ ∀ a, V a → U (G.mul c a)

inductive Box {G : Geometry K} (S : ScalarTopology G) (xs : List X) (q : X → K) :
    ((X → K) → Prop) → Prop where
  | whole : Box S xs q (fun _ => True)
  | coord (i : X) (listed : i ∈ xs) (U : K → Prop) (nearby : S.near (q i) U) :
      Box S xs q (fun p => U (p i))
  | meet {U V} : Box S xs q U → Box S xs q V → Box S xs q (fun p => U p ∧ V p)

def Adherent {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (C : (X → K) → Prop) (q : X → K) : Prop :=
  ∀ U, Box S xs q U → ∃ p, U p ∧ C p

def Continuous {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (f : (X → K) → K) : Prop :=
  ∀ q U, S.near (f q) U → ∃ V, Box S xs q V ∧ ∀ p, V p → U (f p)

private theorem const_cont {G : Geometry K} (S : ScalarTopology G) (xs : List X) (c : K) :
    Continuous S xs (fun _ => c) :=
  fun _ _ h => ⟨_, .whole, fun _ _ => S.contains h⟩

private theorem coord_cont {G : Geometry K} (S : ScalarTopology G)
    (xs : List X) (i : X) (hi : i ∈ xs) : Continuous S xs (fun p => p i) :=
  fun _ U h => ⟨_, .coord i hi U h, fun _ t => t⟩

private theorem add_cont {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    {f g : (X → K) → K} (hf : Continuous S xs f) (hg : Continuous S xs g) :
    Continuous S xs (fun p => G.add (f p) (g p)) := by
  intro q U h
  obtain ⟨V, W, hv, hw, join⟩ := S.addBox h
  obtain ⟨A, hA, fa⟩ := hf q V hv
  obtain ⟨B, hB, gb⟩ := hg q W hw
  exact ⟨_, .meet hA hB, fun p hp => join _ _ (fa p hp.1) (gb p hp.2)⟩

private theorem scale_cont {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (c : K) {f : (X → K) → K} (hf : Continuous S xs f) :
    Continuous S xs (fun p => G.mul c (f p)) := by
  intro q U h
  obtain ⟨V, hv, scale⟩ := S.scaleBox h
  obtain ⟨A, ha, fa⟩ := hf q V hv
  exact ⟨A, ha, fun p hp => scale _ (fa p hp)⟩

theorem comparison_at_adherent {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    {C : (X → K) → Prop} {q : X → K} {f g : (X → K) → K}
    (hf : Continuous S xs f) (hg : Continuous S xs g) (atPoint : Adherent S xs C q)
    (comparison : ∀ p, C p → G.le (f p) (g p)) : G.le (f q) (g q) := by
  apply G.closed_order
  intro gap
  obtain ⟨m, gm, mf⟩ := G.intermediate gap
  obtain ⟨A, ha, ga⟩ := hg q _ (S.upper gm)
  obtain ⟨B, hb, fb⟩ := hf q _ (S.lower mf)
  obtain ⟨p, ⟨pa,pb⟩, pc⟩ := atPoint _ (.meet ha hb)
  exact G.incompatible (G.trans (ga p pa) (fb p pb)) (comparison p pc)

def sum (G : Geometry K) (xs : List X) (q : X → K) : K :=
  match xs with
  | [] => G.zero
  | i :: rest => G.add (q i) (sum G rest q)

def mix (G : Geometry K) (a b : K) (q r : X → K) (i : X) : K :=
  G.add (G.mul a (q i)) (G.mul b (r i))

def Simplex (G : Geometry K) (xs : List X) (q : X → K) : Prop :=
  (∀ i, i ∈ xs → G.le G.zero (q i)) ∧ sum G xs q = G.one

private theorem four_add (G : Geometry K) (a b c d : K) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc, ← G.add_assoc]

theorem finite_sum_mix (G : Geometry K) (xs : List X) (a b : K) (q r : X → K) :
    sum G xs (mix G a b q r) = G.add (G.mul a (sum G xs q)) (G.mul b (sum G xs r)) := by
  induction xs with
  | nil => change G.zero = G.add (G.mul a G.zero) (G.mul b G.zero)
           rw [G.mul_zero, G.mul_zero, G.zero_add]
  | cons i xs ih =>
    change G.add (G.add _ _) (sum G xs _) = G.add (G.mul a (G.add _ _)) (G.mul b (G.add _ _))
    rw [ih, G.mul_add, G.mul_add, four_add]

theorem finite_sum_continuous {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (terms : List X) (listed : ∀ i, i ∈ terms → i ∈ xs) :
    Continuous S xs (sum G terms) := by
  induction terms with
  | nil => exact const_cont S xs G.zero
  | cons i rest ih =>
    exact add_cont S xs (coord_cont S xs i (listed i (.head _)))
      (ih (fun j hj => listed j (.tail _ hj)))

structure LinearTest {G : Geometry K} (S : ScalarTopology G) (xs : List X) where
  value : (X → K) → K
  add : ∀ q r, value (fun i => G.add (q i) (r i)) = G.add (value q) (value r)
  scale : ∀ a q, value (fun i => G.mul a (q i)) = G.mul a (value q)
  continuous : Continuous S xs value

private theorem LinearTest.mix_value {G : Geometry K} {S : ScalarTopology G} {xs : List X}
    (F : LinearTest S xs) (a b : K) (q r : X → K) :
    F.value (mix G a b q r) = G.add (G.mul a (F.value q)) (G.mul b (F.value r)) := by
  change F.value (fun i => G.add (G.mul a (q i)) (G.mul b (r i))) = _
  rw [F.add, F.scale, F.scale]

def Feasible {G : Geometry K} {S : ScalarTopology G} {xs : List X}
    (F : J → LinearTest S xs) (bound : J → K) (q : X → K) : Prop :=
  Simplex G xs q ∧ ∀ j, G.le ((F j).value q) (bound j)

private theorem mass_monotone (G : Geometry K) {a b u x y : K} (ha : G.le G.zero a)
    (hb : G.le G.zero b) (hNorm : G.add a b = G.one)
    (hx : G.le x u) (hy : G.le y u) : G.le (G.add (G.mul a x) (G.mul b y)) u := by
  have h := G.add_mono (G.monotone_mul ha hx) (G.monotone_mul hb hy)
  rw [← G.add_mul, hNorm, G.one_mul] at h
  exact h

theorem simplex_mix (G : Geometry K) (xs : List X) {q r : X → K} {a b : K}
    (ha : G.le G.zero a) (hb : G.le G.zero b) (ab : G.add a b = G.one)
    (hq : Simplex G xs q) (hr : Simplex G xs r) : Simplex G xs (mix G a b q r) := by
  constructor
  · intro i hi
    have lower := G.add_mono (G.monotone_mul ha (hq.1 i hi)) (G.monotone_mul hb (hr.1 i hi))
    rw [G.mul_zero, G.mul_zero, G.zero_add] at lower
    exact lower
  · rw [finite_sum_mix, hq.2, hr.2, G.mul_one, G.mul_one, ab]

theorem feasible_mixture {G : Geometry K} {S : ScalarTopology G} {xs : List X}
    (F : J → LinearTest S xs) (bound : J → K) {q r : X → K} {a b : K}
    (ha : G.le G.zero a) (hb : G.le G.zero b) (ab : G.add a b = G.one)
    (hq : Feasible F bound q) (hr : Feasible F bound r) : Feasible F bound (mix G a b q r) := by
  refine ⟨simplex_mix G xs ha hb ab hq.1 hr.1, ?_⟩
  intro j
  rw [(F j).mix_value]
  exact mass_monotone G ha hb ab (hq.2 j) (hr.2 j)

theorem feasible_at_closure {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (F : J → LinearTest S xs) (bound : J → K) {q : X → K}
    (h : Adherent S xs (Feasible F bound) q) : Feasible F bound q := by
  have sumC := finite_sum_continuous S xs xs (fun _ h => h)
  have oneC := const_cont S xs G.one
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    exact comparison_at_adherent S xs (const_cont S xs G.zero) (coord_cont S xs i hi) h
      (fun _ hp => hp.1.1 i hi)
  · have le := comparison_at_adherent S xs sumC oneC h (fun p hp =>
      (hp.1.2.symm ▸ G.le_refl G.one : G.le (sum G xs p) G.one))
    have ge := comparison_at_adherent S xs oneC sumC h (fun p hp =>
      (hp.1.2.symm ▸ G.le_refl G.one : G.le G.one (sum G xs p)))
    exact G.tight (fun lt => G.incompatible lt ge) (fun lt => G.incompatible lt le)
  · intro j
    exact comparison_at_adherent S xs (F j).continuous (const_cont S xs (bound j)) h
      (fun _ hp => hp.2 j)


def dot (G : Geometry K) (terms : List X) (w q : X → K) : K :=
  sum G terms (fun i => G.mul (w i) (q i))

private theorem dot_add (G : Geometry K) (terms : List X) (w q r : X → K) :
    dot G terms w (fun i => G.add (q i) (r i)) = G.add (dot G terms w q) (dot G terms w r) := by
  induction terms with
  | nil => exact (G.zero_add _).symm
  | cons i terms ih =>
    change G.add (G.mul _ (G.add _ _)) (dot G terms w _) =
      G.add (G.add (G.mul _ _) _) (G.add (G.mul _ _) _)
    rw [G.mul_add, ih, four_add]
    rfl

private theorem dot_scale (G : Geometry K) (terms : List X) (w q : X → K) (a : K) :
    dot G terms w (fun i => G.mul a (q i)) = G.mul a (dot G terms w q) := by
  induction terms with
  | nil => exact (G.mul_zero _).symm
  | cons i terms ih =>
    change G.add (G.mul (w i) (G.mul a (q i))) (dot G terms w _) =
      G.mul a (G.add (G.mul (w i) (q i)) (dot G terms w q))
    rw [← G.mul_assoc, G.mul_comm (w i) a, G.mul_assoc, ih, G.mul_add]

theorem dot_continuous {G : Geometry K} (S : ScalarTopology G) (xs terms : List X)
    (w : X → K) (listed : ∀ i, i ∈ terms → i ∈ xs) : Continuous S xs (dot G terms w) := by
  induction terms with
  | nil => exact const_cont S xs _
  | cons i terms ih =>
    exact add_cont S xs (scale_cont S xs _ (coord_cont S xs i (listed i (.head _))))
      (ih (fun j hj => listed j (.tail _ hj)))

def moment {G : Geometry K} (S : ScalarTopology G) (xs : List X) (w : X → K) : LinearTest S xs :=
  ⟨dot G xs w, dot_add G xs w, fun a q => dot_scale G xs w q a,
    dot_continuous S xs xs w (fun _ h => h)⟩

/-- A proper filter of eventual properties. Only this fragment is needed
to combine any finite set of coordinate convergence tests. -/
structure Eventually (D : Type t) where
  holds : (D → Prop) → Prop
  all : holds (fun _ => True)
  both : ∀ {P Q}, holds P → holds Q → holds (fun d => P d ∧ Q d)
  mono : ∀ {P Q}, holds P → (∀ d, P d → Q d) → holds Q
  witness : ∀ {P}, holds P → ∃ d, P d

def Converges {D : Type t} {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (E : Eventually D) (v : D → X → K) (q : X → K) : Prop :=
  ∀ i, i ∈ xs → ∀ U, S.near (q i) U → E.holds (fun d => U (v d i))

private theorem box_eventual {D : Type t} {G : Geometry K} {S : ScalarTopology G} {xs : List X}
    {E : Eventually D} {v : D → X → K} {q : X → K} (limit : Converges S xs E v q)
    {U} (hbox : Box S xs q U) : E.holds (fun d => U (v d)) := by
  induction hbox with
  | whole => exact E.all
  | coord i hi U near => exact limit i hi U near
  | meet _ _ ih jt => exact E.both ih jt

theorem feasible_limit {D : Type t} {G : Geometry K} (S : ScalarTopology G) (xs : List X)
    (F : J → LinearTest S xs) (bound : J → K) (E : Eventually D) (v : D → X → K) (q : X → K)
    (limit : Converges S xs E v q) (eventual : E.holds (fun d => Feasible F bound (v d))) :
    Feasible F bound q := by
  apply feasible_at_closure S xs F bound
  intro U near
  obtain ⟨d, hit, hd⟩ := E.witness (E.both (box_eventual limit near) eventual)
  exact ⟨v d, hit, hd⟩

namespace Rational

open Optimization

/-- A cleared signed affine inequality. Adding the positive or negative
threshold to the opposite coefficient vector incorporates bounds via the
normalization of every candidate histogram. -/
structure Test (X : Type v) where
  left : X → Nat
  right : X → Nat

def Passes (xs : List X) (L : Test X) (q : X → Nat) : Prop :=
  weightedSum xs q L.left ≤ weightedSum xs q L.right

def Domain (xs : List X) (F : J → Test X) (q : X → Nat) : Prop :=
  0 < sumMass xs q ∧ ∀ j, Passes xs (F j) q

private theorem add_weights (xs : List X) (q r : X → Nat) :
    sumMass xs (fun i => q i + r i) = sumMass xs q + sumMass xs r := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (q i+r i)+sumMass xs (fun i => q i+r i) = (q i+sumMass xs q)+(r i+sumMass xs r)
    rw [ih, Nat.add_assoc, Nat.add_left_comm (r i), ← Nat.add_assoc]

private theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem weights_congr (xs : List X) (a b : X → Nat) (h : ∀ i, i ∈ xs → a i = b i) :
    sumMass xs a = sumMass xs b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change a i + sumMass xs a = b i + sumMass xs b
    rw [h i (.head _), ih (fun j hj => h j (.tail _ hj))]

/-- Integer counts for mixing two normalized laws with rational weights
a/(a+b) and b/(a+b), even when their initial totals differ. -/
def counts (xs : List X) (a b : Nat) (q r : X → Nat) (i : X) : Nat :=
  (a * sumMass xs r) * q i + (b * sumMass xs q) * r i

theorem mix_total (xs : List X) (a b : Nat) (q r : X → Nat) :
    sumMass xs (counts xs a b q r) = (a+b) * (sumMass xs q * sumMass xs r) := by
  unfold counts
  rw [add_weights, mass_rescale, mass_rescale, Arithmetic.mul_assoc, Arithmetic.mul_assoc,
    Nat.mul_comm (sumMass xs r) (sumMass xs q), distribute]

theorem mix_moment (xs : List X) (a b : Nat) (q r w : X → Nat) :
    weightedSum xs (counts xs a b q r) w =
      (a * sumMass xs r) * weightedSum xs q w + (b * sumMass xs q) * weightedSum xs r w := by
  unfold weightedSum counts
  have he (i : X) : ((a*sumMass xs r)*q i + (b*sumMass xs q)*r i)*w i =
      (a*sumMass xs r)*(q i*w i) + (b*sumMass xs q)*(r i*w i) := by
    rw [distribute, Arithmetic.mul_assoc (a*sumMass xs r), Arithmetic.mul_assoc (b*sumMass xs q)]
  rw [weights_congr xs _ _ (fun i _ => he i), add_weights, mass_rescale, mass_rescale]

theorem mixture (xs : List X) (F : J → Test X) (a b : Nat) (q r : X → Nat)
    (ht : 0 < a+b) (hq : Domain xs F q) (hr : Domain xs F r) :
    Domain xs F (counts xs a b q r) := by
  constructor
  · rw [mix_total]
    exact Nat.mul_pos ht (Nat.mul_pos hq.1 hr.1)
  · intro j
    unfold Passes
    rw [mix_moment, mix_moment]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hq.2 j)) (Nat.mul_le_mul_left _ (hr.2 j))

/-- The release's three-atom normalized experiment with all denominators
cleared. Each old reading at one third can coexist with the required
difference of one third. Keeping both contradicts the positive total. -/
theorem individually_not_jointly_preservable :
    (∃ x y z : Nat, x+y+z = 3 ∧ 3*x = 3 + 3*y ∧ 3*x = 3) ∧
    (∃ x y z : Nat, x+y+z = 3 ∧ 3*x = 3 + 3*y ∧ 3*y = 3) ∧
    ¬ (∃ n x y : Nat, 0 < n ∧ 3*x = n+3*y ∧ 3*x = n ∧ 3*y = n) := by
  refine ⟨⟨1,0,2,rfl,rfl,rfl⟩, ⟨2,1,0,rfl,rfl,rfl⟩, ?_⟩
  rintro ⟨n,x,y,hn,h,ha,hb⟩
  rw [ha, hb] at h
  have lt := Nat.lt_add_of_pos_right (n := n) hn
  exact Nat.lt_irrefl n (Nat.lt_of_lt_of_eq lt h.symm)


/-- Each normalized atom weight differs by at most 1/t. The two
inequalities avoid signed subtraction and division. -/
def Close (xs : List X) (t : Nat) (q p : X → Nat) : Prop :=
  let n := sumMass xs q
  let m := sumMass xs p
  ∀ i, i ∈ xs →
    (m*t)*q i ≤ (n*t)*p i + m*n ∧
    (n*t)*p i ≤ (m*t)*q i + m*n

private theorem add_shuffle (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

/-- The sum of coefficient magnitudes controls variation under individual
coordinate errors. This calculation also works at zero weights. -/
theorem moment_error (xs : List X) (q p w : X → Nat) (A B E : Nat)
    (h : ∀ i, i ∈ xs → A*q i ≤ B*p i+E) :
    A*weightedSum xs q w ≤ B*weightedSum xs p w + E*sumMass xs w := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have head := Nat.mul_le_mul_right (w i) (h i (.head _))
    rw [Arithmetic.mul_assoc A, distribute, Arithmetic.mul_assoc B] at head
    have total := Nat.add_le_add head (ih (fun j hj => h j (.tail _ hj)))
    change A*(q i*w i + weightedSum xs q w) ≤ B*(p i*w i + weightedSum xs p w) + E*(w i+sumMass xs w)
    rw [Nat.mul_add, Nat.mul_add B, Nat.mul_add E]
    rw [add_shuffle] at total
    exact total

def size (xs : List X) (L : Test X) : Nat := (sumMass xs L.left + sumMass xs L.right) + 1

/-- From coordinate accuracy and an approximate inequality at p, bound
the error at q. The one extra unit in size pays for the error already
present at p. All comparisons are on the original integer mass tables. -/
theorem transfer_slack (xs : List X) (q p : X → Nat) (L : Test X) (t : Nat)
    (mp : 0 < sumMass xs p) (close : Close xs t q p)
    (pass : t*weightedSum xs p L.left ≤ t*weightedSum xs p L.right + sumMass xs p) :
    t*weightedSum xs q L.left ≤ t*weightedSum xs q L.right + sumMass xs q * size xs L := by
  let n := sumMass xs q
  let m := sumMass xs p
  let lq := weightedSum xs q L.left
  let rq := weightedSum xs q L.right
  let lp := weightedSum xs p L.left
  let rp := weightedSum xs p L.right
  let wl := sumMass xs L.left
  let wr := sumMass xs L.right
  have left : (m*t)*lq ≤ (n*t)*lp + (m*n)*wl :=
    moment_error xs q p L.left _ _ _ (fun i hi => (close i hi).1)
  have right : (n*t)*rp ≤ (m*t)*rq + (m*n)*wr :=
    moment_error xs p q L.right _ _ _ (fun i hi => (close i hi).2)
  have pm := Nat.mul_le_mul_left n pass
  change n*(t*lp) ≤ n*(t*rp + m) at pm
  rw [Nat.mul_add, ← Arithmetic.mul_assoc, ← Arithmetic.mul_assoc] at pm
  have bound : (m*t)*lq ≤ (((m*t)*rq+(m*n)*wr)+n*m)+(m*n)*wl := by
    exact Nat.le_trans left (Nat.le_trans (Nat.add_le_add_right pm _)
      (Nat.add_le_add_right (Nat.add_le_add_right right _) _))
  have group : (((m*t)*rq+(m*n)*wr)+n*m)+(m*n)*wl =
      m*(t*rq + n*((wl+wr)+1)) := by
    rw [Nat.mul_add m, Nat.mul_add n, Nat.mul_add n, Nat.mul_one,
      Nat.mul_add m, Nat.mul_add m, ← Arithmetic.mul_assoc, ← Arithmetic.mul_assoc,
      ← Arithmetic.mul_assoc, Nat.mul_comm n m]
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm (m*n) ((m*n)*wl),
      ← Nat.add_assoc ((m*n)*wr), Nat.add_comm ((m*n)*wr) ((m*n)*wl), ← Nat.add_assoc]
  rw [group, Arithmetic.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound mp

private theorem cancel_add {x y z : Nat} (h : x+y ≤ x+z) : y ≤ z := by
  induction x with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ x ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

/-- Closure for actual rational atom weights in the rational coordinate
metric, including an arbitrary index of rational inequalities. -/
theorem at_metric_closure (xs : List X) (F : J → Test X) (q : X → Nat)
    (hq : 0 < sumMass xs q) (h : ∀ t, 0 < t → ∃ p, Domain xs F p ∧ Close xs t q p) :
    Domain xs F q := by
  refine ⟨hq, ?_⟩
  intro j
  let n := sumMass xs q
  let w := size xs (F j)
  let t := n*w+1
  obtain ⟨p,hp,box⟩ := h t (Nat.zero_lt_succ _)
  have pass := Nat.le_trans (Nat.mul_le_mul_left t (hp.2 j))
    (Nat.le_add_right (t*weightedSum xs p (F j).right) (sumMass xs p))
  have bound := transfer_slack xs q p (F j) t hp.1 box pass
  unfold Passes
  apply Nat.le_of_not_gt
  intro bad
  have more := Nat.mul_le_mul_left t bad
  change t*(weightedSum xs q (F j).right + 1) ≤ t*weightedSum xs q (F j).left at more
  rw [Nat.mul_add, Nat.mul_one] at more
  have impossible := cancel_add (Nat.le_trans more bound)
  exact (Nat.not_succ_le_self (n*w)) impossible

/-- A constructive point of the completed finite rational simplex is
presented by Cauchy histograms. Every approximant has positive total
and therefore normalized nonnegative atom masses. -/
structure Name (xs : List X) where
  atStage : Nat → X → Nat
  positive : ∀ n, 0 < sumMass xs (atStage n)
  cauchy : ∀ t, 0 < t → ∃ n, ∀ a b, n ≤ a → n ≤ b → Close xs t (atStage a) (atStage b)

def EventuallyClose (xs : List X) (t : Nat) (a b : Name xs) : Prop :=
  ∃ n, ∀ m, n ≤ m → Close xs t (a.atStage m) (b.atStage m)

def SamePoint (xs : List X) (a b : Name xs) : Prop :=
  ∀ t, 0 < t → EventuallyClose xs t a b

/-- The normalized signed moment difference at a real point is nonpositive
when its excess is eventually at most every positive reciprocal tolerance. -/
def RealPasses (xs : List X) (L : Test X) (a : Name xs) : Prop :=
  ∀ t, 0 < t → ∃ n, ∀ m, n ≤ m →
    t*weightedSum xs (a.atStage m) L.left ≤
      t*weightedSum xs (a.atStage m) L.right + sumMass xs (a.atStage m)

def RealDomain (xs : List X) (F : J → Test X) (a : Name xs) : Prop :=
  ∀ j, RealPasses xs (F j) a

/-- Metric closure on the Cauchy names themselves, allowing different
feasible real approximants at each accuracy and no uniformity in j. -/
theorem real_metric_closure (xs : List X) (F : J → Test X) (a : Name xs)
    (h : ∀ t, 0 < t → ∃ b, RealDomain xs F b ∧ EventuallyClose xs t a b) : RealDomain xs F a := by
  intro j k hk
  let w := size xs (F j)
  have hw : 0 < w := Nat.zero_lt_succ _
  let t := w*k
  have ht : 0 < t := Nat.mul_pos hw hk
  obtain ⟨b, ok, n, near⟩ := h t ht
  obtain ⟨v,hv⟩ := ok j t ht
  refine ⟨n+v, ?_⟩
  intro m hm
  have cm := near m (Nat.le_trans (Nat.le_add_right n v) hm)
  have pm := hv m (Nat.le_trans (Nat.le_add_left v n) hm)
  have bd := transfer_slack xs (a.atStage m) (b.atStage m) (F j) t (b.positive m) cm pm
  change (w*k)*_ ≤ (w*k)*_ + sumMass xs (a.atStage m)*w at bd
  rw [Arithmetic.mul_assoc, Arithmetic.mul_assoc, Nat.mul_comm (sumMass xs (a.atStage m)) w,
    ← Nat.mul_add] at bd
  exact Nat.le_of_mul_le_mul_left bd hw

theorem real_domain_transport (xs : List X) (F : J → Test X) {a b : Name xs}
    (same : SamePoint xs a b) (hb : RealDomain xs F b) : RealDomain xs F a :=
  real_metric_closure xs F a (fun k hk => ⟨b, hb, same k hk⟩)

theorem close_self (xs : List X) (t : Nat) (q : X → Nat) : Close xs t q q := by
  intro i _
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Embed a positive histogram by its constant Cauchy sequence. -/
def constant (xs : List X) (q : X → Nat) (hq : 0 < sumMass xs q) : Name xs where
  atStage := fun _ => q
  positive := fun _ => hq
  cauchy := fun k _ => ⟨0, fun _ _ _ _ => close_self xs k q⟩

/-- Restricting the closed real inequality to constant names recovers
the original histogram comparison in both directions. -/
theorem pass_constant (xs : List X) (L : Test X) (q : X → Nat) (hq : 0 < sumMass xs q) :
    RealPasses xs L (constant xs q hq) ↔ Passes xs L q := by
  constructor
  · intro h
    let n := sumMass xs q
    let t := n+1
    obtain ⟨m, hm⟩ := h t (Nat.zero_lt_succ _)
    have bound := hm m (Nat.le_refl _)
    change t*weightedSum xs q L.left ≤ t*weightedSum xs q L.right + n at bound
    apply Nat.le_of_not_gt
    intro bad
    have more := Nat.mul_le_mul_left t bad
    change t*(weightedSum xs q L.right + 1) ≤ t*weightedSum xs q L.left at more
    rw [Nat.mul_add, Nat.mul_one] at more
    exact (Nat.not_succ_le_self n) (cancel_add (Nat.le_trans more bound))
  · intro h k _
    exact ⟨0, fun _ _ => Nat.le_trans (Nat.mul_le_mul_left k h) (Nat.le_add_right _ _)⟩

end Rational

end Edition.Constraints

#print axioms Edition.Constraints.Geometry
#print axioms Edition.Constraints.ScalarTopology
#print axioms Edition.Constraints.Box
#print axioms Edition.Constraints.Adherent
#print axioms Edition.Constraints.Continuous
#print axioms Edition.Constraints.comparison_at_adherent
#print axioms Edition.Constraints.sum
#print axioms Edition.Constraints.mix
#print axioms Edition.Constraints.Simplex
#print axioms Edition.Constraints.finite_sum_mix
#print axioms Edition.Constraints.finite_sum_continuous
#print axioms Edition.Constraints.LinearTest
#print axioms Edition.Constraints.Feasible
#print axioms Edition.Constraints.simplex_mix
#print axioms Edition.Constraints.feasible_mixture
#print axioms Edition.Constraints.feasible_at_closure
#print axioms Edition.Constraints.dot
#print axioms Edition.Constraints.dot_continuous
#print axioms Edition.Constraints.moment
#print axioms Edition.Constraints.Eventually
#print axioms Edition.Constraints.Converges
#print axioms Edition.Constraints.feasible_limit
#print axioms Edition.Constraints.Rational.Test
#print axioms Edition.Constraints.Rational.Passes
#print axioms Edition.Constraints.Rational.Domain
#print axioms Edition.Constraints.Rational.counts
#print axioms Edition.Constraints.Rational.mix_total
#print axioms Edition.Constraints.Rational.mix_moment
#print axioms Edition.Constraints.Rational.mixture
#print axioms Edition.Constraints.Rational.individually_not_jointly_preservable
#print axioms Edition.Constraints.Rational.Close
#print axioms Edition.Constraints.Rational.moment_error
#print axioms Edition.Constraints.Rational.size
#print axioms Edition.Constraints.Rational.transfer_slack
#print axioms Edition.Constraints.Rational.at_metric_closure
#print axioms Edition.Constraints.Rational.Name
#print axioms Edition.Constraints.Rational.EventuallyClose
#print axioms Edition.Constraints.Rational.SamePoint
#print axioms Edition.Constraints.Rational.RealPasses
#print axioms Edition.Constraints.Rational.RealDomain
#print axioms Edition.Constraints.Rational.real_metric_closure
#print axioms Edition.Constraints.Rational.real_domain_transport
#print axioms Edition.Constraints.Rational.close_self
#print axioms Edition.Constraints.Rational.constant
#print axioms Edition.Constraints.Rational.pass_constant
