set_option genInjectivity false
namespace Edition.FiniteRealChain

/-- The ordinary scalar identities used for normalization, support and
summing a finite table. None refers to an accounting score. -/
structure MassAlgebra (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  nonneg : K → Prop
  pos : K → Prop
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  mul_zero : ∀ x, mul x zero = zero
  zero_mul : ∀ x, mul zero x = zero
  mul_one : ∀ x, mul x one = x
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_nonneg : nonneg zero
  one_nonneg : nonneg one
  mul_nonneg : ∀ {x y}, nonneg x → nonneg y → nonneg (mul x y)
  not_pos_zero : ¬ pos zero
  pos_mul : ∀ {x y}, pos x → pos y → pos (mul x y)
  pos_mul_iff : ∀ {x y}, nonneg x → nonneg y → (pos (mul x y) ↔ pos x ∧ pos y)

variable {K : Type} (A : MassAlgebra K)

def sum {X : Type} (xs : List X) (f : X → K) : K :=
  xs.foldr (fun x acc => A.add (f x) acc) A.zero

theorem sum_congr {X : Type} (xs : List X) {f g : X → K}
    (h : ∀ i, i ∈ xs → f i = g i) : sum A xs f = sum A xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change A.add (f x) (sum A xs f) = A.add (g x) (sum A xs g)
    rw [h x (List.Mem.head _), ih (fun i e => h i (List.Mem.tail _ e))]

theorem sum_append {X : Type} (xs ys : List X) (f : X → K) :
    sum A (xs ++ ys) f = A.add (sum A xs f) (sum A ys f) := by
  induction xs with
  | nil => exact (A.zero_add _).symm
  | cons x xs ih =>
    change A.add (f x) (sum A (xs ++ ys) f) = A.add (A.add (f x) (sum A xs f)) (sum A ys f)
    rw [ih,A.add_assoc]

theorem sum_map {X Y : Type} (xs : List X) (f : X → Y) (g : Y → K) :
    sum A (xs.map f) g = sum A xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (A.add (g (f x))) ih

def cart {X Y : Type} : List X → List Y → List (X × Y)
  | [], _ => []
  | x::xs, ys => ys.map (fun y => (x,y)) ++ cart xs ys

theorem sum_cart {X Y : Type} (xs : List X) (ys : List Y) (f : X × Y → K) :
    sum A (cart xs ys) f = sum A xs (fun i => sum A ys (fun j => f (i,j))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sum A (ys.map (fun y => (x,y)) ++ cart xs ys) f =
      A.add (sum A ys (fun y => f (x,y))) (sum A xs (fun i => sum A ys (fun j => f (i,j))))
    rw [sum_append,sum_map,ih]

theorem sum_scale {X : Type} (xs : List X) (c : K) (f : X → K) :
    sum A xs (fun i => A.mul c (f i)) = A.mul c (sum A xs f) := by
  induction xs with
  | nil => exact (A.mul_zero _).symm
  | cons x xs ih =>
    change A.add (A.mul c (f x)) (sum A xs (fun i => A.mul c (f i))) =
      A.mul c (A.add (f x) (sum A xs f))
    rw [ih,A.mul_add]

def point {X : Type} [DecidableEq X] (i j : X) : K :=
  if i=j then A.one else A.zero

/-- The indexing list contains each coordinate of the carrier exactly once. -/
structure Enumeration {X : Type} (xs : List X) : Prop where
  full : ∀ i, i ∈ xs
  nodup : xs.Nodup

private theorem app_cases {X : Type} {z : X} (a b : List X) (h : z ∈ a++b) : z ∈ a ∨ z ∈ b := by
  induction a with
  | nil => exact Or.inr h
  | cons x xs ih =>
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl s => exact Or.inl (.tail _ s)
      | inr s => exact Or.inr s

private theorem map_origin {X Y : Type} (f : X → Y) {z} (xs : List X) (h : z ∈ xs.map f) :
    ∃ a, a ∈ xs ∧ f a = z := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨_,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨a,ha,eq⟩ := ih h
      exact ⟨a,.tail _ ha,eq⟩

private theorem row_mem {X Y : Type} (x : X) (ys : List Y) (y : Y) (h : y ∈ ys) :
    (x,y) ∈ ys.map (fun j => (x,j)) := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem cart_mem {X Y : Type} {xs : List X} {x} (hx : x ∈ xs) {ys : List Y} {y} (hy : y ∈ ys) :
    (x,y) ∈ cart xs ys := by
  induction hx with
  | head => exact List.mem_append_left _ (row_mem _ _ _ hy)
  | tail _ _ ih => exact List.mem_append_right _ ih

private theorem cart_fst {X Y : Type} {p : X × Y} (xs : List X) (ys : List Y) (h : p ∈ cart xs ys) :
    p.1 ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases app_cases _ _ h with
    | inl s =>
      obtain ⟨j,_,rfl⟩ := map_origin (fun j => (x,j)) ys s
      exact .head _
    | inr s => exact .tail _ (ih s)

private theorem append_distinct {X : Type} (xs ys : List X) (left : xs.Nodup) (right : ys.Nodup)
    (dis : ∀ x, x ∈ xs → x ∉ ys) : (xs++ys).Nodup := by
  induction left with
  | nil => exact right
  | cons ne _ ih =>
    apply List.Pairwise.cons _ (ih (fun x hx => dis x (.tail _ hx)))
    intro z h eq
    cases app_cases _ _ h with
    | inl s => exact ne z s eq
    | inr s => exact dis _ (.head _) (eq.symm ▸ s)

private theorem row_distinct {X Y : Type} (x : X) {ys : List Y} (distinct : ys.Nodup) :
    (ys.map (fun j => (x,j))).Nodup := by
  induction distinct with
  | nil => exact .nil
  | cons ne _ ih =>
    apply List.Pairwise.cons _ ih
    intro p hp eq
    obtain ⟨j,hj,ej⟩ := map_origin (fun j => (x,j)) _ hp
    exact ne j hj (congrArg Prod.snd (eq.trans ej.symm))

private theorem cart_distinct {X Y : Type} {xs : List X} (ys : List Y) (ex : xs.Nodup)
    (ey : ∀ x, x ∈ xs → ys.Nodup) : (cart xs ys).Nodup := by
  induction ex with
  | nil => exact .nil
  | cons ne _ ih =>
    apply append_distinct _ _ (row_distinct _ (ey _ (.head _))) (ih fun x hx => ey x (.tail _ hx))
    intro p hp hr
    obtain ⟨j,_,eq⟩ := map_origin _ _ hp
    exact ne _ (cart_fst _ _ hr) (congrArg Prod.fst eq)

theorem enumerates_cart {X Y : Type} {xs : List X} {ys : List Y}
    (ex : Enumeration xs) (ey : ∀ _ : X, Enumeration ys) : Enumeration (cart xs ys) :=
  ⟨fun p => cart_mem (ex.full p.1) ((ey p.1).full p.2),
    cart_distinct ys ex.nodup (fun x _ => (ey x).nodup)⟩

structure Atoms (X : Type) [DecidableEq X] where
  list : List X
  enum : Enumeration list
  point_total : ∀ i, sum A list (point A i) = A.one

structure Valid {X : Type} (xs : List X) (p : X → K) : Prop where
  nonnegative : ∀ i, A.nonneg (p i)
  normalized : sum A xs p = A.one
  domain : Enumeration xs

def Dom {X : Type} (q p : X → K) :=
  ∀ i, A.pos (q i) → A.pos (p i)

def joint {X Y : Type} (p : X → K) (r : X → Y → K) (z : X × Y) : K :=
  A.mul (p z.1) (r z.1 z.2)

theorem point_valid {X : Type} [DecidableEq X] (F : Atoms A X) (i : X) :
    Valid A F.list (point A i) := by
  refine ⟨?_,F.point_total i,F.enum⟩
  intro j
  unfold point
  split <;> first | exact A.one_nonneg | exact A.zero_nonneg

theorem joint_valid {X Y : Type} {xs : List X} {ys : List Y}
    {p : X → K} {r : X → Y → K} (vp : Valid A xs p)
    (vr : ∀ i, Valid A ys (r i)) :
    Valid A (cart xs ys) (joint A p r) := by
  refine ⟨fun z => A.mul_nonneg (vp.1 z.1) ((vr z.1).1 z.2), ?_,enumerates_cart vp.domain (fun x => (vr x).domain)⟩
  rw [sum_cart]
  calc
    _ = sum A xs p := by
      apply sum_congr
      intro i _
      change sum A ys (fun j => A.mul (p i) (r i j)) = p i
      rw [sum_scale,(vr i).2,A.mul_one]
    _ = _ := vp.2

/-- A common cost on finite transitions, as in §10. The chain rule
quantifies over general valid factorized laws. It contains no atom-score
reduction, no symmetric-diagonal computation and no logarithm. -/
structure Accounting where
  cost : {X : Type} → (X → K) → (X → K) → K
  congr : ∀ {X : Type} {q p q' p' : X → K},
    (∀ i, q i = q' i) → (∀ i, p i = p' i) → cost q p = cost q' p'
  self : ∀ {X : Type} (xs : List X) {p : X → K}, Valid A xs p → cost p p = A.zero
  chain : ∀ {X Y : Type} (xs : List X) (ys : List Y) {q p : X → K}
    {r s : X → Y → K}, Valid A xs q → Valid A xs p → Dom A q p →
    (∀ i, Valid A ys (r i)) → (∀ i, Valid A ys (s i)) →
    (∀ i, A.pos (q i) → Dom A (r i) (s i)) →
    cost (joint A q r) (joint A p s) =
      A.add (cost q p) (sum A xs (fun i => A.mul (q i) (cost (r i) (s i))))
  swap : ∀ {X Y : Type} (xs : List X) (ys : List Y) {r s : X × Y → K},
    Valid A (cart xs ys) r → Valid A (cart xs ys) s → Dom A r s →
    cost r s = cost (fun z : Y × X => r (z.2,z.1)) (fun z : Y × X => s (z.2,z.1))

theorem point_dom {X : Type} [DecidableEq X] (p : X → K) {i : X}
    (hp : A.pos (p i)) : Dom A (point A i) p := by
  intro j hj
  by_cases e : i=j
  · exact e ▸ hp
  · exact (A.not_pos_zero (by simpa only [point,ite_eq_right e] using hj)).elim

theorem diagonal_dom {X : Type} [DecidableEq X] {q p : X → K}
    (access : Dom A q p) :
    Dom A (joint A q (point A)) (joint A p (fun _ => q)) := by
  intro z hi
  obtain ⟨i,j⟩ := z
  change A.pos (A.mul (q i) (point A i j)) at hi
  change A.pos (A.mul (p i) (q j))
  by_cases e : i=j
  · subst j
    rw [point,ite_eq_left rfl,A.mul_one] at hi
    exact A.pos_mul (access i hi) hi
  · rw [point,ite_eq_right e,A.mul_zero] at hi
    exact (A.not_pos_zero hi).elim

/-- The same finite joint is evaluated in both factor orders. This derives
the whole real-weighted atom-score balance without deciding positivity
of any atom or choosing a conditional on a zero-weight branch. -/
theorem diagonal_balance {X : Type} [DecidableEq X] (F : Atoms A X) (D : Accounting A)
    {q p : X → K} (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p) :
    A.add (D.cost q p) (sum A F.list (fun i => A.mul (q i) (D.cost (point A i) q))) =
      sum A F.list (fun i => A.mul (q i) (D.cost (point A i) p)) := by
  let d := joint A q (point A)
  let r := joint A p (fun _ => q)
  let r' := joint A q (fun _ => p)
  have h₁ := D.chain F.list F.list vq vp access (point_valid A F) (fun _ => vq)
    (fun i hi => point_dom A q hi)
  have h₂ := D.chain F.list F.list vq vq (fun _ h => h) (point_valid A F) (fun _ => vp)
    (fun i hi => point_dom A p (access i hi))
  have diag := D.swap F.list F.list (joint_valid A vq (point_valid A F))
    (joint_valid A vp (fun _ => vq)) (diagonal_dom A access)
  have ds (z : X × X) : d (z.2,z.1) = d z := by
    obtain ⟨i,j⟩ := z
    change A.mul (q j) (point A j i) = A.mul (q i) (point A i j)
    by_cases e : i=j
    · subst j
      rfl
    · have es : j≠i := fun h => e h.symm
      rw [point,ite_eq_right es,point,ite_eq_right e,A.mul_zero,A.mul_zero]
  have rs (z : X × X) : r (z.2,z.1) = r' z := A.mul_comm (p z.2) (q z.1)
  change D.cost d r = D.cost (fun z : X × X => d (z.2,z.1))
    (fun z : X × X => r (z.2,z.1)) at diag
  have swapped : D.cost d r = D.cost d r' := diag.trans (D.congr ds rs)
  change D.cost d r = _ at h₁
  change D.cost d r' = _ at h₂
  rw [D.self F.list vq, A.zero_add] at h₂
  exact h₁.symm.trans (swapped.trans h₂)

theorem sum_zero {X : Type} (xs : List X) {f : X → K}
    (hv : ∀ i, i ∈ xs → f i = A.zero) : sum A xs f = A.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change A.add (f x) (sum A xs f) = A.zero
    rw [hv x (List.Mem.head _), ih (fun i e => hv i (List.Mem.tail _ e)), A.zero_add]

theorem common_channel {X Y : Type} (D : Accounting A)
    (xs : List X) (ys : List Y) {q p : X → K} {r : X → Y → K}
    (vq : Valid A xs q) (vp : Valid A xs p) (access : Dom A q p)
    (vr : ∀ i, Valid A ys (r i)) :
    D.cost (joint A q r) (joint A p r) = D.cost q p := by
  have h := D.chain xs ys vq vp access vr vr (fun _ _ _ v => v)
  rw [sum_zero A xs (fun i _ => by rw [D.self ys (vr i),A.mul_zero]), A.add_zero] at h
  exact h

theorem joint_dom {X Y : Type} {xs : List X} {ys : List Y}
    {q p : X → K} {r s : X → Y → K}
    (vq : Valid A xs q) (access : Dom A q p)
    (vr : ∀ i, Valid A ys (r i)) (rows : ∀ i, A.pos (q i) → Dom A (r i) (s i)) :
    Dom A (joint A q r) (joint A p s) := by
  intro z h
  have hs := (A.pos_mul_iff (vq.1 z.1) ((vr z.1).1 z.2)).mp h
  exact A.pos_mul (access _ hs.1) (rows _ hs.1 _ hs.2)

/-- A common reverse channel certifies lossless aggregation, e.g. the
is-this-atom flag. Both joint equalities are ordinary pointwise tables. -/
theorem common_channel_reversed {X Y : Type} (D : Accounting A)
    (xs : List X) (ys : List Y) {q p : X → K} {q' p' : Y → K}
    {r : X → Y → K} {s : Y → X → K}
    (vq : Valid A xs q) (vp : Valid A xs p) (access : Dom A q p)
    (vq' : Valid A ys q') (vp' : Valid A ys p') (access' : Dom A q' p')
    (vr : ∀ i, Valid A ys (r i)) (vs : ∀ j, Valid A xs (s j))
    (eqQ : ∀ z : Y × X, joint A q r (z.2,z.1) = joint A q' s z)
    (eqP : ∀ z : Y × X, joint A p r (z.2,z.1) = joint A p' s z) :
    D.cost q p = D.cost q' p' := by
  have forward := common_channel A D xs ys vq vp access vr
  have backward := common_channel A D ys xs vq' vp' access' vs
  have h := D.swap xs ys (joint_valid A vq vr) (joint_valid A vp vr)
    (joint_dom A vq access vr (fun _ _ _ h => h))
  exact forward.symm.trans (h.trans ((D.congr eqQ eqP).trans backward))

theorem sum_add {X : Type} (xs : List X) (f g : X → K) :
    sum A xs (fun i => A.add (f i) (g i)) = A.add (sum A xs f) (sum A xs g) := by
  induction xs with
  | nil => exact (A.zero_add _).symm
  | cons x xs ih =>
    change A.add (A.add (f x) (g x)) (sum A xs (fun i => A.add (f i) (g i))) =
      A.add (A.add (f x) (sum A xs f)) (A.add (g x) (sum A xs g))
    rw [ih, A.add_assoc, ← A.add_assoc (g x), A.add_comm (g x), A.add_assoc, ← A.add_assoc (f x)]

/-- Convert the already-derived diagonal balance to a sum of
point-score differences without importing subtraction. -/
theorem cost_eq_of_atom_differences {X : Type} [DecidableEq X]
    (F : Atoms A X) (D : Accounting A) {q p : X → K}
    (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p)
    (cancel : ∀ {a b c}, A.add a c = A.add b c → a = b)
    (diff : X → K)
    (difference : ∀ i, A.add (diff i) (A.mul (q i) (D.cost (point A i) q)) =
      A.mul (q i) (D.cost (point A i) p)) :
    D.cost q p = sum A F.list diff := by
  apply cancel
  refine (diagonal_balance A F D vq vp access).trans ?_
  exact (sum_congr A _ (fun i _ => (difference i).symm)).trans (sum_add A _ _ _)

#print axioms diagonal_balance
#print axioms common_channel_reversed
#print axioms cost_eq_of_atom_differences
end Edition.FiniteRealChain
