import Edition.PointScore

set_option genInjectivity false

namespace Edition.Accounting

/-- A finite alphabet enumerated with multiplicity one at every coordinate. -/
def sumN {X : Type} (xs : List X) (f : X → Nat) : Nat :=
  xs.foldr (fun x s => f x + s) 0

def indicator {X : Type} [DecidableEq X] (i x : X) : Nat := if x=i then 1 else 0

structure Alphabet (X : Type) [DecidableEq X] where
  atoms : List X
  once : ∀ i, sumN atoms (indicator i) = 1

structure Hist (X : Type) where
  den : Nat
  num : X → Nat

def Valid {X : Type} [DecidableEq X] (F : Alphabet X) (p : Hist X) : Prop :=
  0 < p.den ∧ sumN F.atoms p.num = p.den

def Same {X : Type} (p q : Hist X) : Prop := ∀ i, p.num i*q.den = q.num i*p.den

def Dom {X : Type} (q p : Hist X) : Prop := ∀ i, 0 < q.num i → 0 < p.num i

def point {X : Type} [DecidableEq X] (i : X) : Hist X := ⟨1,indicator i⟩

def joint {X Y : Type} (q : Hist X) (r : X → Hist Y) (m : Nat) : Hist (X × Y) :=
  ⟨q.den*m,fun z => q.num z.1*(r z.1).num z.2⟩

def swap {X Y : Type} (q : Hist (X × Y)) : Hist (Y × X) :=
  ⟨q.den,fun z => q.num (z.2,z.1)⟩

def cart {X Y : Type} (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

private theorem sum_ext {X : Type} (xs : List X) {f g : X → Nat} (eq : ∀ x, f x = g x) :
    sumN xs f = sumN xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (congrArg (· + sumN xs f) (eq x)).trans (congrArg (g x + ·) ih)

private theorem sum_append {X : Type} (xs ys : List X) (f : X → Nat) :
    sumN (xs++ys) f = sumN xs f + sumN ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg (f x + ·) ih).trans (Nat.add_assoc _ _ _).symm

private theorem sum_map {X Y : Type} (xs : List X) (g : X → Y) (f : Y → Nat) :
    sumN (xs.map g) f = sumN xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f (g x) + ·) ih

private theorem sum_cart {X Y : Type} (xs : List X) (ys : List Y) (f : X × Y → Nat) :
    sumN (cart xs ys) f = sumN xs (fun x => sumN ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sumN ((ys.map (fun y => (x,y))) ++ cart xs ys) f = _
    rw [sum_append,sum_map,ih]
    rfl

private theorem sum_scale {X : Type} (xs : List X) (f : X → Nat) (n : Nat) :
    sumN xs (fun x => n * f x) = n*sumN xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero _).symm
  | cons x xs ih => exact (congrArg (n*f x + ·) ih).trans (Nat.mul_add _ _ _).symm

private theorem sum_scale_right {X : Type} (xs : List X) (f : X → Nat) (n : Nat) :
    sumN xs (fun x => f x * n) = sumN xs f * n :=
  (sum_ext xs (fun x => Nat.mul_comm (f x) n)).trans ((sum_scale xs f n).trans (Nat.mul_comm _ _))

private theorem ind_hit {X : Type} [DecidableEq X] (i : X) : indicator i i = 1 := ite_eq_left rfl
private theorem ind_miss {X : Type} [DecidableEq X] {i j : X} (h : j ≠ i) :
    indicator i j = 0 := ite_eq_right h

private theorem ind_pair {X Y : Type} [DecidableEq X] [DecidableEq Y] (i : X) (j : Y) (x : X) (y : Y) :
    indicator (i,j) (x,y) = indicator i x * indicator j y := by
  by_cases ex : x=i
  · subst x
    rw [ind_hit,Nat.one_mul]
    by_cases ey : y=j
    · subst y; rw [ind_hit,ind_hit]
    · exact (ind_miss (fun e => ey (congrArg Prod.snd e))).trans (ind_miss ey).symm
  · rw [ind_miss ex,Nat.zero_mul]
    exact ind_miss (fun e => ex (congrArg Prod.fst e))

def Alphabet.pairs {X Y : Type} [DecidableEq X] [DecidableEq Y] (F : Alphabet X) (H : Alphabet Y) :
    Alphabet (X × Y) where
  atoms := cart F.atoms H.atoms
  once := by
    intro ⟨i,j⟩
    rw [sum_cart]
    have row (x : X) : sumN H.atoms (fun y => indicator (i,j) (x,y)) = indicator i x := by
      rw [sum_ext _ (fun y => ind_pair i j x y),sum_scale,H.once,Nat.mul_one]
    exact (sum_ext _ row).trans (F.once i)

theorem valid_point {X : Type} [DecidableEq X] (F : Alphabet X) (i : X) : Valid F (point i) :=
  ⟨Nat.zero_lt_succ _,F.once i⟩

theorem valid_joint {X Y : Type} [DecidableEq X] [DecidableEq Y] (F : Alphabet X) (H : Alphabet Y)
    (q : Hist X) (r : X → Hist Y) (m : Nat) (hq : Valid F q) (hm : 0 < m)
    (rows : ∀ x, Valid H (r x) ∧ (r x).den = m) : Valid (F.pairs H) (joint q r m) := by
  refine ⟨Nat.mul_pos hq.1 hm,?_⟩
  change sumN (cart F.atoms H.atoms) (fun z => q.num z.1*(r z.1).num z.2) = q.den*m
  rw [sum_cart]
  have row (x : X) : sumN H.atoms (fun y => q.num x*(r x).num y) = q.num x*m :=
    (sum_scale _ _ _).trans (congrArg (q.num x * ·) ((rows x).1.2.trans (rows x).2))
  exact (sum_ext _ row).trans ((sum_scale_right _ _ _).trans (congrArg (· * m) hq.2))

theorem point_dom {X : Type} [DecidableEq X] {p : Hist X} {i : X} (h : 0 < p.num i) :
    Dom (point i) p := by
  intro j hj
  by_cases e : j=i
  · exact e ▸ h
  · have no : (point i).num j = 0 := ind_miss e
    exact (Nat.lt_irrefl 0 (Eq.mp (congrArg (0 < ·) no) hj)).elim

/-- The score can take values in an arbitrary additive commutative group.
The cleared balance below only uses the monoid half of that structure. -/
structure Additive (G : Type) where
  zero : G
  add : G → G → G
  leftZero : ∀ x, add zero x = x
  rightZero : ∀ x, add x zero = x
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a

def Additive.times {G : Type} (K : Additive G) (n : Nat) (x : G) : G :=
  Nat.rec K.zero (fun _ acc => K.add x acc) n

def mixSum {G X : Type} (K : Additive G) (xs : List X) (q : Hist X) (f : X → G) : G :=
  xs.foldr (fun x s => K.add (K.times (q.num x) (f x)) s) K.zero

/-- Rational probabilities are interpreted as num / den. The constant positive
row denominator condition justifies multiplying raw row entries in joint.
The interpolation is exact on all finite row families presented on a common
denominator. Swap and chain are required only on valid, supported laws. -/
structure Theory {G : Type} (K : Additive G) where
  cost : {X : Type} → Hist X → Hist X → G
  congr : ∀ {X : Type} (q p q' p' : Hist X),
    0 < q.den → 0 < p.den → 0 < q'.den → 0 < p'.den →
    Same q q' → Same p p' → cost q p = cost q' p'
  self : ∀ {X : Type} [DecidableEq X] (F : Alphabet X) (q : Hist X), Valid F q → cost q q = K.zero
  swapLaw : ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (F : Alphabet X) (H : Alphabet Y)
    (q p : Hist (X×Y)), Valid (F.pairs H) q → Valid (F.pairs H) p → Dom q p →
      cost (swap q) (swap p) = cost q p
  chain : ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (F : Alphabet X) (H : Alphabet Y)
    (q p : Hist X) (r s : X → Hist Y) (nr ns : Nat),
    Valid F q → Valid F p → 0 < nr → 0 < ns →
    (∀ x, Valid H (r x) ∧ (r x).den = nr) → (∀ x, Valid H (s x) ∧ (s x).den = ns) →
    Dom q p → (∀ x, 0 < q.num x → Dom (r x) (s x)) →
    K.times q.den (cost (joint q r nr) (joint p s ns)) =
      K.add (K.times q.den (cost q p)) (mixSum K F.atoms q (fun x => cost (r x) (s x)))

private theorem same_of_data {X : Type} {a b : Hist X} (den : a.den = b.den)
    (num : ∀ i, a.num i = b.num i) : Same a b := fun i => (congrArg (a.num i * ·) den.symm).trans
      (congrArg (· * a.den) (num i))
private theorem same_refl {X : Type} (q : Hist X) : Same q q := fun _ => rfl

theorem times_zero {G : Type} (K : Additive G) (n : Nat) : K.times n K.zero = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (K.add K.zero) ih).trans (K.leftZero K.zero)

theorem cost_from_points {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) :
    K.add (K.times q.den (A.cost q p)) (mixSum K F.atoms q (fun i => A.cost (point i) q)) =
      mixSum K F.atoms q (fun i => A.cost (point i) p) := by
  let d := joint q point 1
  let v := joint p (fun _ => q) q.den
  let w := joint q (fun _ => p) p.den
  have dp : ∀ i, Valid F (point i) ∧ (point i).den = 1 := fun i => ⟨valid_point _ _,rfl⟩
  have dd : Same (swap d) d := by
    apply same_of_data (a := swap d) (b := d) rfl
    intro ⟨i,j⟩
    change q.num j*indicator j i = q.num i*indicator i j
    by_cases e : i=j
    · subst j; rfl
    · rw [ind_miss e,ind_miss (Ne.symm e),Nat.mul_zero,Nat.mul_zero]
  have vw : Same (swap v) w := same_of_data (Nat.mul_comm _ _) (fun _ => Nat.mul_comm _ _)
  have supp : Dom d v := by
    intro ⟨i,j⟩ hn
    by_cases e : j=i
    · subst j
      change 0 < q.num i * indicator i i at hn
      rw [ind_hit,Nat.mul_one] at hn
      exact Nat.mul_pos (hs i hn) hn
    · change 0 < q.num i * indicator i j at hn
      rw [ind_miss e,Nat.mul_zero] at hn
      exact (Nat.lt_irrefl _ hn).elim
  have rel := A.swapLaw F F d v
    (valid_joint F F _ _ _ hq (Nat.zero_lt_succ _) dp)
    (valid_joint F F _ _ _ hp hq.1 (fun _ => ⟨hq,rfl⟩)) supp
  have eq : A.cost d w = A.cost d v := (A.congr _ _ _ _ (Nat.mul_pos hq.1 (Nat.zero_lt_succ _)) (Nat.mul_pos hp.1 hq.1)
    (Nat.mul_pos hq.1 (Nat.zero_lt_succ _)) (Nat.mul_pos hq.1 hp.1) dd vw).symm.trans rel
  have one := A.chain F F q p point (fun _ => q) 1 q.den hq hp (Nat.zero_lt_succ _) hq.1
    dp (fun _ => ⟨hq,rfl⟩) hs (fun _ hi => point_dom hi)
  have two := A.chain F F q q point (fun _ => p) 1 p.den hq hq (Nat.zero_lt_succ _) hp.1
    dp (fun _ => ⟨hp,rfl⟩) (fun _ hi => hi) (fun i hi => point_dom (hs i hi))
  rw [A.self _ _ hq,times_zero,K.leftZero] at two
  exact one.symm.trans ((congrArg (K.times q.den) eq.symm).trans two)

def boolAlphabet : Alphabet Bool := ⟨[true,false],fun b => by cases b <;> rfl⟩

def binary (u v : Nat) : Hist Bool := ⟨u+v,fun b => if b then u else v⟩

theorem valid_binary {u v : Nat} (pos : 0 < u+v) : Valid boolAlphabet (binary u v) :=
  ⟨pos,congrArg (u+·) (Nat.add_zero v)⟩

private theorem sum_two {X : Type} (xs : List X) (f g : X → Nat) :
    sumN xs (fun x => f x+g x) = sumN xs f + sumN xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x+g x)+sumN xs (fun i => f i+g i) = (f x+sumN xs f)+(g x+sumN xs g)
    rw [ih,Nat.add_assoc (f x) (g x),Nat.add_left_comm (g x) (sumN xs f),← Nat.add_assoc]

private theorem sum_mono {X : Type} (xs : List X) (f g : X → Nat) (h : ∀ x, f x ≤ g x) :
    sumN xs f ≤ sumN xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (h x) ih

private theorem sum_dirac {X : Type} [DecidableEq X] (F : Alphabet X) (i : X) (a : Nat) :
    sumN F.atoms (fun x => indicator i x*a) = a :=
  (sum_scale_right _ _ _).trans ((congrArg (· * a) (F.once i)).trans (Nat.one_mul _))

private theorem coord_le {X : Type} [DecidableEq X] (F : Alphabet X) (f : X → Nat) (i : X) :
    f i ≤ sumN F.atoms f := by
  have h (x : X) : indicator i x*f i ≤ f x := by
    by_cases e : x=i
    · subst x; rw [ind_hit,Nat.one_mul]; exact Nat.le_refl _
    · rw [ind_miss e,Nat.zero_mul]; exact Nat.zero_le _
  exact Eq.mp (congrArg (· ≤ sumN F.atoms f) (sum_dirac F i (f i))) (sum_mono _ _ _ h)

def other {X : Type} [DecidableEq X] (p : Hist X) (i x : X) : Nat :=
  if x=i then 0 else p.num x

theorem split_atom {X : Type} [DecidableEq X] (F : Alphabet X) (i : X) (p : Hist X) (hp : Valid F p) :
    p.num i + sumN F.atoms (other p i) = p.den := by
  have h (x : X) : indicator i x * p.num i + other p i x = p.num x := by
    by_cases e : x=i
    · subst x
      rw [ind_hit,Nat.one_mul,other,ite_eq_left rfl,Nat.add_zero]
    · rw [ind_miss e,Nat.zero_mul,other,ite_eq_right e,Nat.zero_add]
  exact (congrArg (· + _) (sum_dirac F i (p.num i)).symm).trans
    ((sum_two F.atoms _ _).symm.trans ((sum_ext _ h).trans hp.2))

private theorem scaled_same {X : Type} (q p : Hist X) {k : Nat} (d : p.den=q.den*k)
    (n : ∀ x, p.num x=q.num x*k) : Same q p := by
  intro x
  rw [d,n,← Arithmetic.mul_assoc,Arithmetic.mul_assoc (q.num x) k q.den,Nat.mul_comm k q.den,
    Arithmetic.mul_assoc]

private theorem mix_zero {X G : Type} (K : Additive G) (xs : List X) (q : Hist X) (f : X → G)
    (zero : ∀ x, f x=K.zero) : mixSum K xs q f = K.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change K.add (K.times (q.num x) (f x)) (mixSum K xs q f) = K.zero
    rw [zero,times_zero,ih,K.leftZero]

/-- Any common channel costs zero conditionally. For a point final law its denominator is one. -/
theorem common_point_channel {X Y G : Type} [DecidableEq X] [DecidableEq Y]
    (F : Alphabet X) (H : Alphabet Y) (K : Additive G) (A : Theory K)
    (i : X) (p : Hist X) (hp : Valid F p) (positive : 0 < p.num i)
    (r : X → Hist Y) (m : Nat) (hm : 0 < m) (rows : ∀ x, Valid H (r x) ∧ (r x).den=m) :
    A.cost (joint (point i) r m) (joint p r m) = A.cost (point i) p := by
  have h := A.chain F H (point i) p r r m m (valid_point F i) hp hm hm rows rows
    (point_dom positive) (fun _ _ _ e => e)
  rw [mix_zero _ _ _ _ (fun x => A.self H (r x) (rows x).1),K.rightZero] at h
  change K.add _ K.zero = K.add _ K.zero at h
  rw [K.rightZero,K.rightZero] at h
  exact h

private theorem product_dom {X Y : Type} {q p : Hist X} {r s : X → Hist Y} {m n : Nat}
    (h : Dom q p) (k : ∀ x, 0 < q.num x → Dom (r x) (s x)) : Dom (joint q r m) (joint p s n) := by
  intro ⟨x,y⟩ live
  change 0 < q.num x * (r x).num y at live
  have leftPos : 0 < q.num x := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0,Nat.zero_mul] at live
    exact Nat.lt_irrefl _ live)
  have rightPos : 0 < (r x).num y := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0,Nat.mul_zero] at live
    exact Nat.lt_irrefl _ live)
  exact Nat.mul_pos (h x leftPos) (k x leftPos y rightPos)

def flag {X : Type} [DecidableEq X] (i x : X) : Bool := if x=i then true else false

private theorem normalize_point {X : Type} [DecidableEq X] (F : Alphabet X) (i : X) (v : Nat) (hv : 0 < v) :
    Valid F ⟨v,fun x => indicator i x*v⟩ := ⟨hv,sum_dirac F i v⟩

/-- Reverse rows of the flag channel. On true the row is a point, on false it
is the complement renormalized by its actual integer mass v. -/
def back {X : Type} [DecidableEq X] (i : X) (p : Hist X) (v : Nat) (b : Bool) : Hist X :=
  if b then ⟨v,fun x => indicator i x*v⟩ else ⟨v,other p i⟩

private theorem back_num_point {X : Type} [DecidableEq X] (i x : X) (p : Hist X) (v : Nat) (b : Bool) :
    indicator true b * (back i p v b).num x = (indicator i x * indicator (flag i x) b)*v := by
  by_cases e : x=i
  · subst x
    have hit : flag i i = true := ite_eq_left rfl
    rw [hit]
    cases b with
    | false =>
      change 0 * other p i i = indicator i i * 0 * v
      rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_mul]
    | true =>
      change 1 * (indicator i i * v) = indicator i i * 1 * v
      rw [Nat.one_mul,Nat.mul_one]
  · have miss : flag i x = false := ite_eq_right e
    rw [miss]
    cases b with
    | false =>
      change 0 * other p i x = indicator i x * 1 * v
      rw [ind_miss e,Nat.zero_mul,Nat.zero_mul]
    | true =>
      change 1 * (indicator i x * v) = indicator i x * 0 * v
      rw [ind_miss e,Nat.zero_mul,Nat.one_mul]

private theorem back_num_prior {X : Type} [DecidableEq X] (i x : X) (p : Hist X) (v : Nat) (b : Bool) :
    (binary (p.num i) v).num b * (back i p v b).num x =
      (p.num x * indicator (flag i x) b)*v := by
  by_cases e : x=i
  · subst x
    have hit : flag i i = true := ite_eq_left rfl
    rw [hit]
    cases b with
    | false =>
      change v * other p i i = p.num i * 0 * v
      have z : other p i i = 0 := ite_eq_left rfl
      rw [z,Nat.mul_zero,Nat.mul_zero,Nat.zero_mul]
    | true =>
      change p.num i * (indicator i i * v) = p.num i * 1 * v
      rw [ind_hit,Nat.one_mul,Nat.mul_one]
  · have miss : flag i x = false := ite_eq_right e
    rw [miss]
    cases b with
    | false =>
      change v * other p i x = p.num x * 1 * v
      have oth : other p i x = p.num x := ite_eq_right e
      rw [oth,Nat.mul_one,Nat.mul_comm]
    | true =>
      change p.num i * (indicator i x * v) = p.num x * 0 * v
      rw [ind_miss e,Nat.zero_mul,Nat.mul_zero,Nat.mul_zero,Nat.zero_mul]

theorem cost_point {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (i : X) (p : Hist X) (hp : Valid F p) (hi : 0 < p.num i) :
    A.cost (point i) p = A.cost (point true) (binary (p.num i) (sumN F.atoms (other p i))) := by
  let v := sumN F.atoms (other p i)
  let b := binary (p.num i) v
  have split : b.den = p.den := split_atom F i p hp
  have hB : Valid boolAlphabet b := valid_binary (Eq.mp (congrArg (0 < ·) split.symm) hp.1)
  by_cases zv : v=0
  · have sameP : Same p (point i) := by
      intro x
      change p.num x*1 = indicator i x*p.den
      rw [Nat.mul_one]
      by_cases e : x=i
      · subst x
        rw [ind_hit,Nat.one_mul]
        exact (congrArg (p.num i + ·) zv.symm).trans split
      · rw [ind_miss e,Nat.zero_mul]
        have small := coord_le F (other p i) x
        have bound : p.num x ≤ 0 := by
          change other p i x ≤ v at small
          rw [other,ite_eq_right e,zv] at small
          exact small
        exact Nat.le_antisymm bound (Nat.zero_le _)
    have sameB : Same b (point true) := by
      intro x
      cases x with
      | true =>
        change p.num i*1 = 1*(p.num i+v)
        rw [zv,Nat.mul_one,Nat.one_mul,Nat.add_zero]
      | false =>
        change v*1 = 0*(p.num i+v)
        rw [zv,Nat.zero_mul,Nat.zero_mul]
    have z1 := A.congr (point i) p (point i) (point i) (Nat.zero_lt_succ _) hp.1
      (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (same_refl _) sameP
    have z2 := A.congr (point true) b (point true) (point true) (Nat.zero_lt_succ _) hB.1
      (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (same_refl _) sameB
    exact (z1.trans (A.self F _ (valid_point _ _))).trans
      (z2.trans (A.self boolAlphabet _ (valid_point _ _))).symm
  · have pos := Nat.pos_of_ne_zero zv
    let f (x : X) := point (flag i x)
    let g := back i p v
    have fr (x : X) : Valid boolAlphabet (f x) ∧ (f x).den = 1 := ⟨valid_point _ _,rfl⟩
    have gr (z : Bool) : Valid F (g z) ∧ (g z).den = v := by
      cases z with
      | false => exact ⟨⟨pos,rfl⟩,rfl⟩
      | true => exact ⟨normalize_point F i v pos,rfl⟩
    let a := joint (point i) f 1
    let c := joint p f 1
    let aa := joint (point true) g v
    let cc := joint b g v
    have la := valid_joint F boolAlphabet (point i) f 1 (valid_point F i) (Nat.zero_lt_succ _) fr
    have lc := valid_joint F boolAlphabet p f 1 hp (Nat.zero_lt_succ _) fr
    have sameA : Same (swap a) aa := scaled_same _ _ (k := v)
      (congrArg (· * v) (Nat.mul_one 1).symm) (fun z => back_num_point i z.2 p v z.1)
    have sameC : Same (swap c) cc := scaled_same _ _ (k := v)
      (congrArg (· * v) (split.trans (Nat.mul_one p.den).symm)) (fun z => back_num_prior i z.2 p v z.1)
    have turn := A.swapLaw F boolAlphabet a c la lc (product_dom (point_dom hi) (fun _ _ _ h => h))
    have align := A.congr (swap a) (swap c) aa cc la.1 lc.1
      (Nat.mul_pos (Nat.zero_lt_succ _) pos) (Nat.mul_pos hB.1 pos) sameA sameC
    have forward := common_point_channel F boolAlphabet K A i p hp hi f 1 (Nat.zero_lt_succ _) fr
    have backward := common_point_channel boolAlphabet F K A true b hB hi g v pos gr
    exact forward.symm.trans (turn.symm.trans (align.trans backward))

private theorem minus_split (a b : Nat) (h : a ≤ b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add b
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact (Nat.succ_add _ _).trans (congrArg Nat.succ (ih b (Nat.le_of_succ_le_succ h)))

private theorem left_cancel (a : Nat) {b c : Nat} (h : a+b=a+c) : b=c := by
  induction a with
  | zero => exact (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | succ a ih => exact ih (Nat.succ.inj ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

private theorem mul_sum (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

open Edition.PointScore (Mass)

def lawOfMass (x : Mass) : Hist Bool :=
  ⟨x.den,fun b => if b then x.num else x.den-x.num⟩

theorem mass_valid (x : Mass) : Valid boolAlphabet (lawOfMass x) :=
  ⟨Nat.lt_of_lt_of_le x.positive x.bounded,
    (congrArg (x.num + ·) (Nat.add_zero _)).trans (minus_split _ _ x.bounded)⟩

def coordinate {X : Type} [DecidableEq X] (F : Alphabet X) (p : Hist X)
    (hp : Valid F p) (i : X) (hi : 0 < p.num i) : Mass :=
  ⟨p.num i,p.den,hi,Eq.mp (congrArg (p.num i ≤ ·) hp.2) (coord_le F p.num i)⟩

def atomScore {G : Type} {K : Additive G} (A : Theory K) (x : Mass) : G :=
  A.cost (point true) (lawOfMass x)

theorem cost_coordinate {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (i : X) (p : Hist X) (hp : Valid F p) (hi : 0 < p.num i) :
    A.cost (point i) p = atomScore A (coordinate F p hp i hi) := by
  let x := coordinate F p hp i hi
  let v := sumN F.atoms (other p i)
  have eq : p.num i+v = p.den := split_atom F i p hp
  have rem : v = p.den-p.num i := left_cancel (p.num i) (eq.trans (minus_split _ _ x.bounded).symm)
  have eqv : Same (binary (p.num i) v) (lawOfMass x) := by
    apply same_of_data (a := binary (p.num i) v) (b := lawOfMass x) eq
    intro b
    cases b with
    | true => rfl
    | false => exact rem
  exact (cost_point F K A i p hp hi).trans
    (A.congr (point true) _ (point true) (lawOfMass x)
      (Nat.zero_lt_succ _) (Eq.mp (congrArg (0 < ·) eq.symm) hp.1)
      (Nat.zero_lt_succ _) hp.1 (same_refl _) eqv)

theorem mass_congr {G : Type} {K : Additive G} (A : Theory K) {x y : Mass} (e : x.same y) :
    atomScore A x = atomScore A y := by
  have trueEq : x.num*y.den = y.num*x.den := e.trans (Nat.mul_comm _ _)
  have rest : (x.den-x.num)*y.den = (y.den-y.num)*x.den := by
    apply left_cancel (x.num*y.den)
    calc
      x.num*y.den+(x.den-x.num)*y.den = (x.num+(x.den-x.num))*y.den := (mul_sum _ _ _).symm
      _ = x.den*y.den := congrArg (· * _) (minus_split _ _ x.bounded)
      _ = y.den*x.den := Nat.mul_comm _ _
      _ = (y.num+(y.den-y.num))*x.den := congrArg (· * _) (minus_split _ _ y.bounded).symm
      _ = y.num*x.den+(y.den-y.num)*x.den := mul_sum _ _ _
      _ = x.num*y.den+(y.den-y.num)*x.den := congrArg (· + _) trueEq.symm
  apply A.congr (point true) _ (point true) _ (Nat.zero_lt_succ _) (mass_valid x).1
    (Nat.zero_lt_succ _) (mass_valid y).1 (same_refl _)
  intro b
  cases b with
  | true => exact trueEq
  | false => exact rest

theorem atom_unit {G : Type} (K : Additive G) (A : Theory K) :
    atomScore A Mass.one = K.zero := by
  have eq : Same (lawOfMass Mass.one) (point true) := fun b => by cases b <;> rfl
  exact (A.congr (point true) _ (point true) (point true) (Nat.zero_lt_succ _) (mass_valid _).1
    (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (same_refl _) eq).trans (A.self boolAlphabet _ (valid_point _ _))

theorem atom_product {G : Type} (K : Additive G) (A : Theory K) (x y : Mass) :
    atomScore A (x.mul y) = K.add (atomScore A x) (atomScore A y) := by
  let t := point true
  let final := joint t (fun _ => t) 1
  let prior := joint (lawOfMass x) (fun _ => lawOfMass y) y.den
  let F := boolAlphabet.pairs boolAlphabet
  have same : Same final (point (true,true)) :=
    same_of_data (a := final) (b := point (true,true)) rfl
      (fun z => (ind_pair true true z.1 z.2).symm)
  have law := valid_joint boolAlphabet boolAlphabet (lawOfMass x) (fun _ => lawOfMass y) y.den
    (mass_valid x) (mass_valid y).1 (fun _ => ⟨mass_valid y,rfl⟩)
  have pos : 0 < prior.num (true,true) := Nat.mul_pos x.positive y.positive
  have mark : (coordinate F prior law (true,true) pos).same (x.mul y) := Nat.mul_comm _ _
  have actual : A.cost final prior = atomScore A (x.mul y) :=
    (A.congr final prior (point (true,true)) prior (Nat.zero_lt_succ _) law.1
      (Nat.zero_lt_succ _) law.1 same (same_refl _)).trans
      ((cost_coordinate F K A (true,true) prior law pos).trans (mass_congr A mark))
  have chain := A.chain boolAlphabet boolAlphabet t (lawOfMass x) (fun _ => t) (fun _ => lawOfMass y)
    1 y.den (valid_point _ _) (mass_valid x) (Nat.zero_lt_succ _) (mass_valid y).1
    (fun _ => ⟨valid_point _ _,rfl⟩) (fun _ => ⟨mass_valid y,rfl⟩)
    (point_dom x.positive) (fun _ _ => point_dom y.positive)
  change K.add (A.cost final prior) K.zero =
    K.add (K.add (atomScore A x) K.zero)
      (K.add (K.add (atomScore A y) K.zero) (K.add K.zero K.zero)) at chain
  rw [K.rightZero,K.rightZero,K.rightZero,K.leftZero,K.rightZero] at chain
  exact actual.symm.trans chain

/-- Positivity on genuinely distinct supported laws, in full count coordinates. -/
def Positive {G : Type} {K : Additive G} (A : Theory K) (lt : G → G → Prop) : Prop :=
  ∀ {X : Type} [DecidableEq X] (F : Alphabet X) (q p : Hist X), Valid F q → Valid F p →
    Dom q p → (∃ i, q.num i*p.den ≠ p.num i*q.den) → lt K.zero (A.cost q p)

def readout {G : Type} (K : Additive G) (A : Theory K) (lt : G → G → Prop)
    (irrefl : ∀ g, ¬ lt g g) (asymm : ∀ {g h}, lt g h → ¬ lt h g)
    (growth : ∀ g d, lt K.zero d → lt g (K.add g d)) (positive : Positive A lt) :
    Edition.PointScore.Readout ⟨K.zero,K.add,lt,irrefl,asymm,growth⟩ where
  score := atomScore A
  congr := mass_congr A
  unit := atom_unit K A
  product := atom_product K A
  positive := by
    intro x small
    apply positive boolAlphabet (point true) (lawOfMass x) (valid_point _ _) (mass_valid x)
      (point_dom x.positive)
    refine ⟨true,?_⟩
    change 1*x.den ≠ x.num*1
    rw [Nat.one_mul,Nat.mul_one]
    exact (Nat.ne_of_lt small).symm

/-- A null final atom receives a harmless unit mass representative. Its term
is multiplied by zero, including when the reference atom is null. -/
def observedMass {X : Type} [DecidableEq X] (F : Alphabet X) (q p : Hist X)
    (hp : Valid F p) (hs : Dom q p) (i : X) : Mass :=
  if live : 0 < q.num i then coordinate F p hp i (hs i live) else Mass.one

private theorem mix_point_atom {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G)
    (A : Theory K) (q p : Hist X) (hp : Valid F p) (hs : Dom q p) (xs : List X) :
    mixSum K xs q (fun i => A.cost (point i) p) =
      mixSum K xs q (fun i => atomScore A (observedMass F q p hp hs i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have term : K.times (q.num i) (A.cost (point i) p) =
        K.times (q.num i) (atomScore A (observedMass F q p hp hs i)) := by
      by_cases hi : 0 < q.num i
      · have mark : observedMass F q p hp hs i = coordinate F p hp i (hs i hi) := dite_eq_left hi
        rw [mark,cost_coordinate F K A i p hp (hs i hi)]
      · have z : q.num i=0 := Nat.le_antisymm (Nat.le_of_not_gt hi) (Nat.zero_le _)
        exact Eq.mp (congrArg (fun n => K.times n (A.cost (point i) p) =
          K.times n (atomScore A (observedMass F q p hp hs i))) z.symm) rfl
    exact (congrArg (fun z => K.add z _) term).trans (congrArg (K.add _) ih)

theorem cost_from_atoms {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) :
    K.add (K.times q.den (A.cost q p))
      (mixSum K F.atoms q (fun i => atomScore A (observedMass F q q hq (fun _ h => h) i))) =
      mixSum K F.atoms q (fun i => atomScore A (observedMass F q p hp hs i)) :=
  (congrArg (K.add _) (mix_point_atom F K A q q hq (fun _ h => h) _).symm).trans
    ((cost_from_points F K A q p hq hp hs).trans (mix_point_atom F K A q p hp hs _))

theorem atom_power {G : Type} (K : Additive G) (A : Theory K) (x : Mass) (n : Nat) :
    atomScore A (x.pow n) = K.times n (atomScore A x) := by
  induction n with
  | zero => exact atom_unit K A
  | succ n ih =>
    exact (atom_product K A _ _).trans
      ((K.comm _ _).trans (congrArg (K.add _) ih))

def massProduct {X : Type} (xs : List X) (q : Hist X) (g : X → Mass) : Mass :=
  xs.foldr (fun i acc => ((g i).pow (q.num i)).mul acc) Mass.one

theorem score_product {X G : Type} (K : Additive G) (A : Theory K)
    (xs : List X) (q : Hist X) (g : X → Mass) :
    atomScore A (massProduct xs q g) = mixSum K xs q (fun i => atomScore A (g i)) := by
  induction xs with
  | nil => exact atom_unit K A
  | cons x xs ih =>
    exact (atom_product K A _ _).trans
      ((congrArg (fun z => K.add z _) (atom_power K A (g x) (q.num x))).trans (congrArg (K.add _) ih))

/-- Collapse the two weighted sums to two explicit positive rational masses.
This is the cross-multiplied finite log-ratio formula in the score carrier. -/
theorem cost_product_balance {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G)
    (A : Theory K) (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) :
    K.add (K.times q.den (A.cost q p))
      (atomScore A (massProduct F.atoms q (observedMass F q q hq (fun _ h => h)))) =
      atomScore A (massProduct F.atoms q (observedMass F q p hp hs)) :=
  (congrArg (K.add _) (score_product K A _ _ _)).trans
    ((cost_from_atoms F K A q p hq hp hs).trans (score_product K A _ _ _).symm)

/-- The rational cut of an accounting theory's actual binary cost after
calibration by its half-mass score. No logarithm rule is supplied. -/
theorem accounting_log_cut {G : Type} (K : Additive G) (A : Theory K) (lt : G → G → Prop)
    (irrefl : ∀ g, ¬ lt g g) (asymm : ∀ {g h}, lt g h → ¬ lt h g)
    (growth : ∀ g d, lt K.zero d → lt g (K.add g d)) (positive : Positive A lt)
    (x : Mass) (m n : Nat) :
    lt (K.times m (atomScore A Mass.half)) (K.times n (atomScore A x)) ↔
      x.num^n * 2^m < x.den^n := by
  let J : Edition.PointScore.Grade G := ⟨K.zero,K.add,lt,irrefl,asymm,growth⟩
  have align (g : G) (k : Nat) : K.times k g = J.times g k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (K.comm _ _).trans (congrArg (fun t => K.add t g) ih)
  rw [align,align]
  exact Edition.PointScore.normalized_log_cut (readout K A lt irrefl asymm growth positive) x m n

private theorem interchange {G : Type} (K : Additive G) (a b c d : G) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := calc
  _ = K.add a (K.add b (K.add c d)) := K.assoc _ _ _
  _ = K.add a (K.add (K.add b c) d) := congrArg (K.add a) (K.assoc _ _ _).symm
  _ = K.add a (K.add (K.add c b) d) := congrArg (fun z => K.add a (K.add z d)) (K.comm _ _)
  _ = K.add a (K.add c (K.add b d)) := congrArg (K.add a) (K.assoc _ _ _)
  _ = _ := (K.assoc _ _ _).symm

private theorem times_add {G : Type} (K : Additive G) (n : Nat) (a b : G) :
    K.times n (K.add a b) = K.add (K.times n a) (K.times n b) := by
  induction n with
  | zero => exact (K.leftZero _).symm
  | succ n ih => exact (congrArg (K.add (K.add a b)) ih).trans (interchange K _ _ _ _)

/-- Every rational half-unit comparison of the denominator-cleared transition
cost is computed by finite products. The additional order input is invariance
and reflection of strict order under a common additive translation. -/
theorem transition_cut {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (lt : G → G → Prop) (irrefl : ∀ g, ¬ lt g g) (asymm : ∀ {g h}, lt g h → ¬ lt h g)
    (growth : ∀ g d, lt K.zero d → lt g (K.add g d)) (positive : Positive A lt)
    (shift : ∀ a b c, lt a b ↔ lt (K.add a c) (K.add b c))
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) (m n : Nat) :
    let finalMass := massProduct F.atoms q (observedMass F q q hq (fun _ h => h))
    let priorMass := massProduct F.atoms q (observedMass F q p hp hs)
    lt (K.times m (atomScore A Mass.half)) (K.times n (K.times q.den (A.cost q p))) ↔
      (priorMass.pow n).below ((Mass.half.pow m).mul (finalMass.pow n)) := by
  intro finalMass priorMass
  have balance : K.add (K.times q.den (A.cost q p)) (atomScore A finalMass) = atomScore A priorMass :=
    cost_product_balance F K A q p hq hp hs
  have left : atomScore A ((Mass.half.pow m).mul (finalMass.pow n)) =
      K.add (K.times m (atomScore A Mass.half)) (K.times n (atomScore A finalMass)) :=
    (atom_product K A _ _).trans
      ((congrArg (fun z => K.add z _) (atom_power K A _ m)).trans (congrArg (K.add _) (atom_power K A _ n)))
  have right : K.add (K.times n (K.times q.den (A.cost q p))) (K.times n (atomScore A finalMass)) =
      atomScore A (priorMass.pow n) :=
    (times_add K n _ _).symm.trans ((congrArg (K.times n) balance).trans (atom_power K A _ n).symm)
  apply (shift _ _ (K.times n (atomScore A finalMass))).trans
  rw [←left,right]
  exact Edition.PointScore.compare_iff (readout K A lt irrefl asymm growth positive) _ _

end Edition.Accounting

#print axioms Edition.Accounting.valid_joint
#print axioms Edition.Accounting.cost_from_points
#print axioms Edition.Accounting.cost_point
#print axioms Edition.Accounting.cost_coordinate
#print axioms Edition.Accounting.mass_congr
#print axioms Edition.Accounting.atom_unit
#print axioms Edition.Accounting.atom_product
#print axioms Edition.Accounting.readout
#print axioms Edition.Accounting.observedMass
#print axioms Edition.Accounting.cost_from_atoms
#print axioms Edition.Accounting.atom_power
#print axioms Edition.Accounting.score_product
#print axioms Edition.Accounting.cost_product_balance
#print axioms Edition.Accounting.accounting_log_cut
#print axioms Edition.Accounting.transition_cut
