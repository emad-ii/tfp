import Edition.PositiveSection
set_option genInjectivity false

namespace Edition.PositiveSection.Dyadic
open Edition.OperationalContinuity
open Edition.PositiveSection

/-- At level n each unit of the grid has length 2^(-n). -/
def grid : Nat → Nat
  | 0 => 1
  | n+1 => grid n + grid n

/-- Nested closed dyadic enclosures in [0,1], of width at most 2·2^(-n).
No sign, real equality decision or canonical name is part of the data. -/
structure Point where
  lo : Nat → Nat
  hi : Nat → Nat
  ordered : ∀ n, lo n ≤ hi n
  bounded : ∀ n, hi n ≤ grid n
  narrow : ∀ n, hi n ≤ lo n + 2
  lowerStep : ∀ n, lo n + lo n ≤ lo (n+1)
  upperStep : ∀ n, hi (n+1) ≤ hi n + hi n

def Lt (x y : Point) : Prop := ∃ n, x.hi n < y.lo n
def Le (x y : Point) : Prop := ¬ Lt y x

/-- Exact open 2^(-r)-ball: at a common refinement both cross-distances
between the *outer* enclosure endpoints must be strictly below the radius. -/
def Ball (r : Nat) (x y : Point) : Prop := ∃ k,
  x.hi (r+k) < y.lo (r+k) + grid k ∧ y.hi (r+k) < x.lo (r+k) + grid k

private theorem cancelRight {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem reassoc (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d,
    ← Nat.add_assoc]

private theorem scaledGap {a x : Point} {n b : Nat} (gap : a.hi n + b ≤ x.lo n) :
    ∀ k, a.hi (n+k) + (b * grid k) ≤ x.lo (n+k) := by
  intro k
  induction k with
  | zero =>
    change a.hi n + b * 1 ≤ x.lo n
    rw [Nat.mul_one]
    exact gap
  | succ k ih =>
    change a.hi (n+k+1) + b * (grid k + grid k) ≤ x.lo (n+k+1)
    rw [Nat.mul_add]
    have t := Nat.add_le_add (a.upperStep (n+k)) (Nat.le_refl (b*grid k+b*grid k))
    rw [reassoc] at t
    exact Nat.le_trans t (Nat.le_trans (Nat.add_le_add ih ih) (x.lowerStep (n+k)))

private theorem strictLift {x y : Point} {n m : Nat} (h : x.hi n < y.lo n) (nm : n ≤ m) :
    x.hi m < y.lo m := by
  induction nm with
  | refl => exact h
  | @step m _ ih =>
    exact Nat.lt_of_le_of_lt (x.upperStep m)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ih (Nat.le_of_lt ih)) (y.lowerStep m))

private theorem incompatible {x y : Point} (h : Lt x y) : ¬ Lt y x := by
  rintro ⟨m,hm⟩
  obtain ⟨n,hn⟩ := h
  rcases Nat.le_total m n with mn | nm
  · have bad := Nat.lt_of_lt_of_le (strictLift hm mn) (x.ordered n)
    exact Nat.not_lt_of_ge (y.ordered n) (Nat.lt_trans bad hn)
  · have bad := Nat.lt_of_lt_of_le (strictLift hn nm) (y.ordered m)
    exact Nat.not_lt_of_ge (x.ordered m) (Nat.lt_trans bad hm)

theorem sameLevelLe {x y : Point} (h : Le x y) (n : Nat) : x.lo n ≤ y.hi n :=
  Nat.le_of_not_gt fun bad => h ⟨n,bad⟩

private theorem slack {a b c : Nat} (gap : a+4 ≤ b) (near : b ≤ c+2) : a<c := by
  apply Nat.lt_of_not_ge
  intro ca
  have bad : a+4 ≤ a+2 := Nat.le_trans gap (Nat.le_trans near (Nat.add_le_add_right ca 2))
  exact Nat.not_succ_le_self (a+2) (Nat.le_trans (Nat.le_succ _) bad)

private theorem gap4 {x y : Point} {n : Nat} (h : x.hi n < y.lo n) :
    x.hi (n+2)+4 ≤ y.lo (n+2) := by
  have s := scaledGap (b := 1) h 2
  exact s

private theorem ltLe {x y z : Point} (xy : Lt x y) (yz : Le y z) : Lt x z := by
  obtain ⟨n,h⟩ := xy
  exact ⟨n+2,slack (gap4 h) (Nat.le_trans (sameLevelLe yz _) (z.narrow _))⟩

private theorem leLt {x y z : Point} (xy : Le x y) (yz : Lt y z) : Lt x z := by
  obtain ⟨n,h⟩ := yz
  refine ⟨n+2,?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have upper := Nat.le_trans bad (Nat.le_trans (x.narrow _) (Nat.add_le_add_right (sameLevelLe xy _) 2))
  exact Nat.lt_irrefl _ (slack (gap4 h) upper)

def zero : Point where
  lo := fun _ => 0
  hi := fun _ => 0
  ordered := fun _ => Nat.le_refl _
  bounded := fun _ => Nat.zero_le _
  narrow := fun _ => Nat.zero_le _
  lowerStep := fun _ => Nat.le_refl _
  upperStep := fun _ => Nat.le_refl _

def one : Point where
  lo := grid
  hi := grid
  ordered := fun _ => Nat.le_refl _
  bounded := fun _ => Nat.le_refl _
  narrow := fun _ => Nat.le_add_right _ _
  lowerStep := fun _ => Nat.le_refl _
  upperStep := fun _ => Nat.le_refl _

def interval : Scale Point where
  le := Le
  lt := Lt
  closed := fun h => h
  incompatible := fun h hh => hh h
  weak := incompatible
  leLt := leLt
  ltLe := ltLe
  bottom := zero
  top := one
  least := fun _ ⟨_,h⟩ => Nat.not_lt_zero _ h
  greatest := fun x ⟨n,h⟩ => Nat.not_lt_of_ge (Nat.le_trans (x.ordered n) (x.bounded n)) h

theorem ballSelf (r : Nat) (x : Point) : Ball r x x := by
  have t := Nat.lt_of_le_of_lt (x.narrow (r+2)) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  exact ⟨2,t,t⟩

theorem ballSymm {r x y} (h : Ball r x y) : Ball r y x := by
  obtain ⟨k,hk,kh⟩ := h
  exact ⟨k,kh,hk⟩

theorem lowerBarrier {a x : Point} {n r : Nat} (h : a.hi n < x.lo n) (nr : n≤r)
    {p} (near : Ball r x p) : Lt a p := by
  obtain ⟨k,xp,_⟩ := near
  have big := scaledGap (b := 1) (strictLift h nr) k
  rw [Nat.one_mul] at big
  have smaller := Nat.lt_of_le_of_lt (Nat.le_trans big (x.ordered _)) xp
  refine ⟨r+k,?_⟩
  apply Nat.lt_of_not_ge
  intro rev
  exact Nat.not_lt_of_ge (Nat.add_le_add_right rev _) smaller

theorem upperBarrier {a x : Point} {n r : Nat} (h : x.hi n < a.lo n) (nr : n≤r)
    {p} (near : Ball r x p) : Lt p a := by
  obtain ⟨k,_,px⟩ := near
  have big := scaledGap (b := 1) (strictLift h nr) k
  rw [Nat.one_mul] at big
  have smaller := Nat.lt_of_lt_of_le px (Nat.le_trans (Nat.add_le_add_right (x.ordered _) _) big)
  exact ⟨r+k,smaller⟩

/-- A finite inspection of two enclosures separates points outside a given
open ball. It only decides comparisons of integers at level r+3. -/
theorem nearOrApart (r : Nat) (x y : Point) : Ball r x y ∨ Lt x y ∨ Lt y x := by
  by_cases xy : x.hi (r+3) < y.lo (r+3)+grid 3
  · by_cases yx : y.hi (r+3) < x.lo (r+3)+grid 3
    · exact Or.inl ⟨3,xy,yx⟩
    · apply Or.inr (Or.inl ?_)
      have gap : x.hi (r+3)+4 ≤ x.lo (r+3)+grid 3 :=
        Nat.le_trans (Nat.add_le_add_right (x.narrow _) 4) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
      exact ⟨r+3,slack (Nat.le_trans gap (Nat.le_of_not_gt yx)) (y.narrow _)⟩
  · apply Or.inr (Or.inr ?_)
    have gap : y.hi (r+3)+4 ≤ y.lo (r+3)+grid 3 :=
      Nat.le_trans (Nat.add_le_add_right (y.narrow _) 4) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
    exact ⟨r+3,slack (Nat.le_trans gap (Nat.le_of_not_gt xy)) (x.narrow _)⟩

/-- All relative subbasic open rays pull back to positive-radius balls. -/
def RayPullback {Y : Type u} (C : DenseScale Y) (f : Point → Y) : Prop :=
  (∀ x lo, C.lt lo (f x) → ∃ r, ∀ p, Ball r x p → C.lt lo (f p)) ∧
  (∀ x hi, C.lt (f x) hi → ∃ r, ∀ p, Ball r x p → C.lt (f p) hi)

private theorem lowerRadius {x a : Point} (h : BelowAt interval x a) :
    ∃ n, ∀ r, n ≤ r → ∀ p, Ball r x p → Le a p := by
  rcases h with e | ⟨n,hn⟩
  · cases e
    exact ⟨0,fun _ _ p _ => interval.least p⟩
  · exact ⟨n,fun _ nr _ near => interval.weak (lowerBarrier hn nr near)⟩

private theorem upperRadius {x a : Point} (h : AboveAt interval x a) :
    ∃ n, ∀ r, n ≤ r → ∀ p, Ball r x p → Le p a := by
  rcases h with e | ⟨n,hn⟩
  · cases e
    exact ⟨0,fun _ _ p _ => interval.greatest p⟩
  · exact ⟨n,fun _ nr _ near => interval.weak (upperBarrier hn nr near)⟩

theorem rayPullback_iff_reflect {Y : Type u} (C : DenseScale Y) {f : Point → Y}
    (mon : Monotone interval C f) (dense : DenseRangeBetween interval C f) :
    RayPullback C f ↔ Reflect interval C f := by
  constructor
  · intro cont x y gap
    obtain ⟨mid,xm,my⟩ := C.between gap
    obtain ⟨r,hr⟩ := cont.2 x mid xm
    rcases nearOrApart r x y with near | ordered | rev
    · exact False.elim (C.incompatible my (C.weak (hr y near)))
    · exact ordered
    · exact False.elim (C.incompatible gap (mon (interval.weak rev)))
  · intro ref
    obtain ⟨lower,upper⟩ := probesOfReflect interval C mon dense ref
    constructor
    · intro x lo hlo
      obtain ⟨a,ax,ha⟩ := lower x lo hlo
      obtain ⟨n,hn⟩ := lowerRadius ax
      exact ⟨n,fun p near => C.ltLe ha (mon (hn n (Nat.le_refl _) p near))⟩
    · intro x hi hhi
      obtain ⟨b,xb,hb⟩ := upper x hi hhi
      obtain ⟨n,hn⟩ := upperRadius xb
      exact ⟨n,fun p near => C.leLt (mon (hn n (Nat.le_refl _) p near)) hb⟩

/-- The two radii are positive lengths 2^(-r) and 2^(-s) on the unit
interval. Clipping is automatic at both input endpoints. -/
theorem jointWindow {Y : Type u} (C : DenseScale Y) (f : Point → Point → Y)
    (monL : ∀ y, Monotone interval C (fun x => f x y)) (monR : ∀ x, Monotone interval C (f x))
    (denseL : ∀ y, DenseRangeBetween interval C (fun x => f x y))
    (denseR : ∀ x, DenseRangeBetween interval C (f x))
    (refL : ∀ y, Reflect interval C (fun x => f x y)) (refR : ∀ x, Reflect interval C (f x))
    (x y : Point) (lo hi : Y) (under : C.lt lo (f x y)) (over : C.lt (f x y) hi) :
    ∃ r s, ∀ p q, Ball r x p → Ball s y q → C.lt lo (f p q) ∧ C.lt (f p q) hi := by
  obtain ⟨a,b,c,d,aa,bb,cc,dd,keep⟩ := jointRectangle interval C f monL monR
    (fun y => probesOfReflect interval C (monL y) (denseL y) (refL y))
    (fun x => probesOfReflect interval C (monR x) (denseR x) (refR x)) x y lo hi under over
  obtain ⟨i,Li⟩ := lowerRadius aa
  obtain ⟨j,Uj⟩ := upperRadius bb
  obtain ⟨k,Lk⟩ := lowerRadius cc
  obtain ⟨l,Ul⟩ := upperRadius dd
  exact ⟨i+j,k+l,fun p q xp yq => keep p q
    (Li _ (Nat.le_add_right _ _) _ xp) (Uj _ (Nat.le_add_left _ _) _ xp)
    (Lk _ (Nat.le_add_right _ _) _ yq) (Ul _ (Nat.le_add_left _ _) _ yq)⟩

/-- At a known resolution the real is exactly an integer divided by 2^level. -/
structure Mark where
  point : Point
  level : Nat
  exactAt : point.hi level = point.lo level

private def pref (a : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => a
  | n+1 => f n

/-- Prefix the binary digit 0 or 1, i.e. x ↦ (x+b)/2. -/
private def half (x : Point) (o : Nat → Nat) (bound : ∀ n, o n ≤ grid n)
    (double : ∀ n, o n+o n = o (n+1)) : Point where
  lo := pref 0 (fun n => x.lo n+o n)
  hi := pref 1 (fun n => x.hi n+o n)
  ordered := fun n => by cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.add_le_add_right (x.ordered n) _
  bounded := fun n => by cases n with
    | zero => exact Nat.le_refl _
    | succ n => exact Nat.add_le_add (x.bounded n) (bound n)
  narrow := fun n => by cases n with
    | zero => exact Nat.le_succ _
    | succ n =>
      change x.hi n+o n ≤ (x.lo n+o n)+2
      have width := Nat.add_le_add_right (x.narrow n) (o n)
      rw [Nat.add_assoc, Nat.add_comm 2 (o n), ← Nat.add_assoc] at width
      exact width
  lowerStep := fun n => by cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      change (x.lo n+o n)+(x.lo n+o n) ≤ x.lo (n+1)+o (n+1)
      rw [reassoc,double]
      exact Nat.add_le_add_right (x.lowerStep n) _
  upperStep := fun n => by cases n with
    | zero => exact Nat.add_le_add (x.bounded 0) (bound 0)
    | succ n =>
      change x.hi (n+1)+o (n+1) ≤ (x.hi n+o n)+(x.hi n+o n)
      rw [reassoc,double]
      exact Nat.add_le_add_right (x.upperStep n) _

inductive Code where
  | zero
  | one
  | lower (tail : Code)
  | upper (tail : Code)

def decode : Code → Point
  | .zero => zero
  | .one => one
  | .lower c => half (decode c) (fun _ => 0) (fun _ => Nat.zero_le _) (fun _ => rfl)
  | .upper c => half (decode c) grid (fun _ => Nat.le_refl _) (fun _ => rfl)

theorem codeAt (n v : Nat) (valid : v ≤ grid n) :
    ∃ c : Code, (decode c).lo n = v ∧ (decode c).hi n = v := by
  induction n generalizing v with
  | zero =>
    cases v with
    | zero => exact ⟨.zero,rfl,rfl⟩
    | succ v =>
      have h := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ valid)
      cases h
      exact ⟨.one,rfl,rfl⟩
  | succ n ih =>
    rcases Nat.le_total v (grid n) with low | high
    · obtain ⟨x,l,h⟩ := ih _ low
      exact ⟨.lower x,l,h⟩
    · obtain ⟨j,eq⟩ := Nat.le.dest high
      have hj : j ≤ grid n := by
        rw [← eq, Nat.add_comm (grid n) j] at valid
        exact cancelRight valid
      obtain ⟨x,l,h⟩ := ih j hj
      refine ⟨.upper x,?_,?_⟩
      · exact (congrArg (· + grid n) l).trans ((Nat.add_comm _ _).trans eq)
      · exact (congrArg (· + grid n) h).trans ((Nat.add_comm _ _).trans eq)

theorem gridPoint (n v : Nat) (valid : v ≤ grid n) : ∃ x : Point, x.lo n = v ∧ x.hi n = v := by
  obtain ⟨c,l,h⟩ := codeAt n v valid
  exact ⟨decode c,l,h⟩

private theorem weakLift {x y : Point} {n m} (gap : x.hi n ≤ y.lo n) (nm : n ≤ m) :
    x.hi m ≤ y.lo m := by
  induction nm with
  | refl => exact gap
  | @step m _ ih =>
    exact Nat.le_trans (x.upperStep m) (Nat.le_trans (Nat.add_le_add ih ih) (y.lowerStep m))

private theorem leOfTouch {x y : Point} {n} (h : x.hi n ≤ y.lo n) : Le x y := by
  rintro ⟨m,hm⟩
  rcases Nat.le_total m n with mn | nm
  · exact Nat.not_lt_of_ge (Nat.le_trans (x.ordered _) (Nat.le_trans h (y.ordered _))) (strictLift hm mn)
  · exact Nat.not_lt_of_ge (Nat.le_trans (x.ordered _) (Nat.le_trans (weakLift h nm) (y.ordered _))) hm

theorem compareMarks (a b : Mark) : Le b.point a.point ∨ Lt a.point b.point := by
  let n := a.level+b.level
  have ea := weakLift (Nat.le_of_eq a.exactAt) (Nat.le_add_right a.level b.level)
  have eb := weakLift (Nat.le_of_eq b.exactAt) (Nat.le_add_left b.level a.level)
  by_cases h : a.point.hi n < b.point.lo n
  · exact Or.inr ⟨n,h⟩
  · exact Or.inl (leOfTouch (Nat.le_trans eb (Nat.le_trans (Nat.le_of_not_gt h) ea)))

theorem markBetween {x y : Point} (h : Lt x y) :
    ∃ m : Mark, Lt x m.point ∧ Lt m.point y := by
  obtain ⟨n,hn⟩ := h
  let k := n+2
  let v := x.hi k+1
  have z : v < y.lo k := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) (gap4 hn)
  obtain ⟨p,l,u⟩ := gridPoint k v (Nat.le_trans (Nat.le_of_lt z) (Nat.le_trans (y.ordered _) (y.bounded _)))
  refine ⟨⟨p,k,u.trans l.symm⟩,⟨k,?_⟩,⟨k,?_⟩⟩
  · change x.hi k < p.lo k
    rw [l]
    exact Nat.lt_succ_self _
  · change p.hi k < y.lo k
    rw [u]
    exact z

def target : DenseScale Point where
  toOrderCore := interval.toOrderCore
  between := fun h => by
    obtain ⟨p,lp,pr⟩ := markBetween h
    exact ⟨p.point,lp,pr⟩
  locate := fun {x y} h c => by
    obtain ⟨n,hn⟩ := h
    by_cases side : x.hi (n+2) < c.lo (n+2)
    · exact Or.inl ⟨n+2,side⟩
    · apply Or.inr
      have up := Nat.le_trans (c.narrow _) (Nat.add_le_add_right (Nat.le_of_not_gt side) 2)
      have last : x.hi (n+2)+2 < x.hi (n+2)+4 := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
      exact ⟨n+2,Nat.lt_of_le_of_lt up (Nat.lt_of_lt_of_le last (gap4 hn))⟩

theorem ballWeaken {r s : Nat} (rs : r ≤ s) {x y} (h : Ball s x y) : Ball r x y := by
  induction rs with
  | refl => exact h
  | @step m _ ih =>
    obtain ⟨k,xy,yx⟩ := h
    apply ih
    refine ⟨k+1,?_,?_⟩
    · rw [Nat.succ_add] at xy
      exact Nat.lt_of_lt_of_le xy (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · rw [Nat.succ_add] at yx
      exact Nat.lt_of_lt_of_le yx (Nat.add_le_add_left (Nat.le_add_right _ _) _)

theorem markInBall (r : Nat) (x : Point) : ∃ m : Mark, Ball r x m.point := by
  let n := r+2
  obtain ⟨p,l,u⟩ := gridPoint n (x.lo n) (Nat.le_trans (x.ordered _) (x.bounded _))
  refine ⟨⟨p,n,u.trans l.symm⟩,2,?_,?_⟩
  · change x.hi n < p.lo n + 4
    rw [l]
    exact Nat.lt_of_le_of_lt (x.narrow _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  · change p.hi n < x.lo n + 4
    rw [u]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 3)

theorem markedRange_iff_reflect {Y : Type u} (C : DenseScale Y) {f : Point → Y}
    (mon : Monotone interval C f) (dense : DenseRangeBetween interval C f) :
    MarkedRange interval C Mark.point f ↔ Reflect interval C f := by
  constructor
  · exact reflectOfMarkedRange interval C mon Mark.point compareMarks
  · intro ref a b amin ab bmax
    obtain ⟨x,ax,xb⟩ := dense amin ab bmax
    have rays := (rayPullback_iff_reflect C mon dense).mpr ref
    obtain ⟨i,lo⟩ := rays.1 x a ax
    obtain ⟨j,hi⟩ := rays.2 x b xb
    obtain ⟨m,atM⟩ := markInBall (i+j) x
    exact ⟨m,lo _ (ballWeaken (Nat.le_add_right _ _) atM),hi _ (ballWeaken (Nat.le_add_left _ _) atM)⟩

private theorem bracket (r : Nat) (x : Point) : ∃ lo hi,
    BelowAt interval x lo ∧ AboveAt interval x hi ∧ ∀ p, Le lo p → Le p hi → Ball r x p := by
  let n := r+3
  have left : ∃ lo, BelowAt interval x lo ∧ x.lo n ≤ lo.lo n+1 := by
    cases h : x.lo n with
    | zero => exact ⟨zero,Or.inl rfl,Nat.zero_le _⟩
    | succ v =>
      have valid : v ≤ grid n :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_trans (Nat.le_of_eq h.symm) (x.ordered n)) (x.bounded n))
      obtain ⟨p,l,u⟩ := gridPoint n v valid
      refine ⟨p,Or.inr ⟨n,?_⟩,?_⟩
      · rw [u,h]; exact Nat.lt_succ_self _
      · rw [l]; exact Nat.le_refl _
  have right : ∃ hi, AboveAt interval x hi ∧ hi.hi n ≤ x.hi n+1 := by
    by_cases h : x.hi n < grid n
    · obtain ⟨p,l,u⟩ := gridPoint n (x.hi n+1) h
      exact ⟨p,Or.inr ⟨n,by rw [l]; exact Nat.lt_succ_self _⟩,Nat.le_of_eq u⟩
    · exact ⟨one,Or.inl rfl,Nat.le_trans (Nat.le_of_not_gt h) (Nat.le_succ _)⟩
  obtain ⟨lo,hl,lh⟩ := left
  obtain ⟨hi,hh,rh⟩ := right
  refine ⟨lo,hi,hl,hh,?_⟩
  intro p lp ph
  refine ⟨3,?_,?_⟩
  · have e := Nat.le_trans (sameLevelLe lp n) (p.narrow n)
    have b := Nat.le_trans (x.narrow n) (Nat.add_le_add_right (Nat.le_trans lh (Nat.succ_le_succ e)) 2)
    exact Nat.lt_of_le_of_lt b (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
  · have e := Nat.le_trans (sameLevelLe ph n) (Nat.le_trans rh (Nat.succ_le_succ (x.narrow n)))
    have b := Nat.le_trans (p.narrow n) (Nat.add_le_add_right e 2)
    exact Nat.lt_of_le_of_lt b (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))

def Continuous (f : Point → Point) : Prop :=
  ∀ x t, ∃ r, ∀ p, Ball r x p → Ball t (f x) (f p)

theorem continuous_iff_reflect {f : Point → Point} (mon : Monotone interval target f)
    (dense : DenseRangeBetween interval target f) :
    Continuous f ↔ Reflect interval target f := by
  constructor
  · intro cont x y gap
    obtain ⟨n,hn⟩ := gap
    obtain ⟨r,hr⟩ := cont x n
    rcases nearOrApart r x y with near | yes | rev
    · have bad := upperBarrier hn (Nat.le_refl n) (hr y near)
      exact False.elim (incompatible bad bad)
    · exact yes
    · exact False.elim (target.incompatible ⟨n,hn⟩ (mon (interval.weak rev)))
  · intro ref x t
    have rays := (rayPullback_iff_reflect target mon dense).mpr ref
    obtain ⟨lo,hi,hl,hh,inside⟩ := bracket t (f x)
    have lower : ∃ i, ∀ p, Ball i x p → Le lo (f p) := by
      rcases hl with eq | strict
      · cases eq; exact ⟨0,fun p _ => interval.least (f p)⟩
      · obtain ⟨i,keep⟩ := rays.1 x lo strict
        exact ⟨i,fun p near => interval.weak (keep p near)⟩
    have upper : ∃ j, ∀ p, Ball j x p → Le (f p) hi := by
      rcases hh with eq | strict
      · cases eq; exact ⟨0,fun p _ => interval.greatest (f p)⟩
      · obtain ⟨j,keep⟩ := rays.2 x hi strict
        exact ⟨j,fun p near => interval.weak (keep p near)⟩
    obtain ⟨i,il⟩ := lower
    obtain ⟨j,jh⟩ := upper
    exact ⟨i+j,fun p h => inside _ (il p (ballWeaken (Nat.le_add_right _ _) h))
      (jh p (ballWeaken (Nat.le_add_left _ _) h))⟩

theorem continuous_iff_markedRange {f : Point → Point} (mon : Monotone interval target f)
    (dense : DenseRangeBetween interval target f) :
    Continuous f ↔ MarkedRange interval target Mark.point f :=
  (continuous_iff_reflect mon dense).trans (markedRange_iff_reflect target mon dense).symm

def JointContinuous (f : Point → Point → Point) : Prop :=
  ∀ x y t, ∃ r s, ∀ p q, Ball r x p → Ball s y q → Ball t (f x y) (f p q)

/-- Strict-reflecting, densely ranged sections yield joint continuity. All four
outer boundary cases are included. Absorbing constant sections are allowed. -/
theorem jointContinuousOfReflect (f : Point → Point → Point)
    (monL : ∀ y, Monotone interval target (fun x => f x y))
    (monR : ∀ x, Monotone interval target (f x))
    (denseL : ∀ y, DenseRangeBetween interval target (fun x => f x y))
    (denseR : ∀ x, DenseRangeBetween interval target (f x))
    (refL : ∀ y, Reflect interval target (fun x => f x y)) (refR : ∀ x, Reflect interval target (f x)) :
    JointContinuous f := by
  intro x y t
  obtain ⟨lo,hi,hl,hh,inside⟩ := bracket t (f x y)
  have L := fun y => probesOfReflect interval target (monL y) (denseL y) (refL y)
  have R := fun x => probesOfReflect interval target (monR x) (denseR x) (refR x)
  have lower : ∃ i j, ∀ p q, Ball i x p → Ball j y q → Le lo (f p q) := by
    rcases hl with eq | strict
    · cases eq; exact ⟨0,0,fun p q _ _ => interval.least (f p q)⟩
    · obtain ⟨a,ax,la⟩ := (L y).1 x lo strict
      obtain ⟨c,cy,lc⟩ := (R a).1 y lo la
      obtain ⟨i,ip⟩ := lowerRadius ax
      obtain ⟨j,jq⟩ := lowerRadius cy
      exact ⟨i,j,fun p q xp yq => target.weak (target.ltLe (target.ltLe lc
        (monR a (jq _ (Nat.le_refl _) _ yq))) (monL q (ip _ (Nat.le_refl _) _ xp)))⟩
  have upper : ∃ i j, ∀ p q, Ball i x p → Ball j y q → Le (f p q) hi := by
    rcases hh with eq | strict
    · cases eq; exact ⟨0,0,fun p q _ _ => interval.greatest (f p q)⟩
    · obtain ⟨b,xb,bh⟩ := (L y).2 x hi strict
      obtain ⟨d,yd,dh⟩ := (R b).2 y hi bh
      obtain ⟨i,ip⟩ := upperRadius xb
      obtain ⟨j,jq⟩ := upperRadius yd
      exact ⟨i,j,fun p q xp yq => target.weak (target.leLt (monL q (ip _ (Nat.le_refl _) _ xp))
        (target.leLt (monR b (jq _ (Nat.le_refl _) _ yq)) dh))⟩
  obtain ⟨i,j,lh⟩ := lower
  obtain ⟨k,l,rh⟩ := upper
  exact ⟨i+k,j+l,fun p q xp yq => inside _
    (lh p q (ballWeaken (Nat.le_add_right _ _) xp) (ballWeaken (Nat.le_add_right _ _) yq))
    (rh p q (ballWeaken (Nat.le_add_left _ _) xp) (ballWeaken (Nat.le_add_left _ _) yq))⟩

theorem jointContinuous_iff_markedSections (f : Point → Point → Point)
    (monL : ∀ y, Monotone interval target (fun x => f x y))
    (monR : ∀ x, Monotone interval target (f x))
    (denseL : ∀ y, DenseRangeBetween interval target (fun x => f x y))
    (denseR : ∀ x, DenseRangeBetween interval target (f x)) :
    JointContinuous f ↔
      (∀ y, MarkedRange interval target Mark.point (fun x => f x y)) ∧
      (∀ x, MarkedRange interval target Mark.point (f x)) := by
  constructor
  · intro joint
    constructor
    · intro y
      apply (continuous_iff_markedRange (monL y) (denseL y)).mp
      intro x t
      obtain ⟨i,j,h⟩ := joint x y t
      exact ⟨i,fun p xp => h p y xp (ballSelf j y)⟩
    · intro x
      apply (continuous_iff_markedRange (monR x) (denseR x)).mp
      intro y t
      obtain ⟨i,j,h⟩ := joint x y t
      exact ⟨j,fun q yq => h x q (ballSelf i x) yq⟩
  · intro marks
    exact jointContinuousOfReflect f monL monR denseL denseR
      (fun y => reflectOfMarkedRange interval target (monL y) Mark.point compareMarks (marks.1 y))
      (fun x => reflectOfMarkedRange interval target (monR x) Mark.point compareMarks (marks.2 x))

/-- Equality of the represented reals, allowing different enclosure names. -/
def Equivalent (x y : Point) : Prop := Le x y ∧ Le y x

theorem equivalent_iff_allBalls {x y : Point} : Equivalent x y ↔ ∀ r, Ball r x y := by
  constructor
  · intro eq r
    rcases nearOrApart r x y with h | h | h
    · exact h
    · exact False.elim (eq.2 h)
    · exact False.elim (eq.1 h)
  · intro near
    constructor
    · rintro ⟨n,hn⟩
      have h := lowerBarrier hn (Nat.le_refl n) (near n)
      exact incompatible h h
    · rintro ⟨n,hn⟩
      have h := upperBarrier hn (Nat.le_refl n) (near n)
      exact incompatible h h

theorem monotone_respects_names {f : Point → Point} (mon : Monotone interval target f)
    {x y} (h : Equivalent x y) : Equivalent (f x) (f y) := ⟨mon h.1,mon h.2⟩

/-- Raw, arbitrary-input range density already rules out failure of each
individual marked window. This does not commute double negation with ∀. -/
theorem dnMarkedWindow {Y : Type u} (C : DenseScale Y) {f : Point → Y}
    (mon : Monotone interval C f) (dense : DenseRangeBetween interval C f) {a b}
    (amin : C.le (f interval.bottom) a) (ab : C.lt a b) (bmax : C.le b (f interval.top)) :
    DN (∃ m : Mark, C.lt a (f m.point) ∧ C.lt (f m.point) b) := by
  obtain ⟨x,ax,xb⟩ := dense amin ab bmax
  apply dnBind (dnLowerProbe interval C f mon dense x a ax)
  rintro ⟨lo,hl,al⟩
  apply dnBind (dnUpperProbe interval C f mon dense x b xb)
  rintro ⟨hi,hh,hb⟩
  obtain ⟨i,li⟩ := lowerRadius hl
  obtain ⟨j,hj⟩ := upperRadius hh
  obtain ⟨m,near⟩ := markInBall (i+j) x
  exact dnPure ⟨m,C.ltLe al (mon (li _ (Nat.le_add_right _ _) _ near)),
    C.leLt (mon (hj _ (Nat.le_add_left _ _) _ near)) hb⟩

theorem codeExact (c : Code) : ∃ n, (decode c).hi n = (decode c).lo n := by
  induction c with
  | zero => exact ⟨0,rfl⟩
  | one => exact ⟨0,rfl⟩
  | lower c ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,h⟩
  | upper c ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,congrArg (· + grid n) h⟩

/-- A finite code and two integer comparisons certify an entire source query. -/
def CodedWindow (f : Point → Point) (a b : Point) : Prop :=
  ∃ c : Code, ∃ n m : Nat, a.hi n < (f (decode c)).lo n ∧ (f (decode c)).hi m < b.lo m

theorem codedWindow_iff_mark {f : Point → Point} (mon : Monotone interval target f) {a b} :
    CodedWindow f a b ↔ ∃ m : Mark, Lt a (f m.point) ∧ Lt (f m.point) b := by
  constructor
  · rintro ⟨c,n,k,lo,hi⟩
    obtain ⟨j,hj⟩ := codeExact c
    exact ⟨⟨decode c,j,hj⟩,⟨n,lo⟩,⟨k,hi⟩⟩
  · rintro ⟨m,am,mb⟩
    let n := m.level
    obtain ⟨c,l,u⟩ := codeAt n (m.point.lo n) (Nat.le_trans (m.point.ordered _) (m.point.bounded _))
    have eq : Equivalent (decode c) m.point :=
      ⟨leOfTouch (Nat.le_of_eq u),leOfTouch (Nat.le_of_eq (m.exactAt.trans l.symm))⟩
    obtain ⟨i,hi⟩ := ltLe am (mon eq.2)
    obtain ⟨j,hj⟩ := leLt (mon eq.1) mb
    exact ⟨c,i,j,hi,hj⟩

theorem dnCodedWindow {f : Point → Point} (mon : Monotone interval target f)
    (dense : DenseRangeBetween interval target f) {a b}
    (amin : Le (f zero) a) (ab : Lt a b) (bmax : Le b (f one)) :
    DN (CodedWindow f a b) :=
  dnBind (dnMarkedWindow target mon dense amin ab bmax)
    (fun h => dnPure ((codedWindow_iff_mark mon).mpr h))

theorem continuous_iff_codedWindows {f : Point → Point} (mon : Monotone interval target f)
    (dense : DenseRangeBetween interval target f) :
    Continuous f ↔ ∀ {a b}, Le (f zero) a → Lt a b → Le b (f one) → CodedWindow f a b := by
  constructor
  · intro cont a b amin ab bmax
    exact (codedWindow_iff_mark mon).mpr (((continuous_iff_markedRange mon dense).mp cont) amin ab bmax)
  · intro hit
    exact (continuous_iff_markedRange mon dense).mpr
      (fun amin ab bmax => (codedWindow_iff_mark mon).mp (hit amin ab bmax))

/-- Applying the finite-window repair directly needs no separate proof
of arbitrary-input density: the finite witnesses already imply it. -/
theorem jointContinuousOfCodedWindows (f : Point → Point → Point)
    (monL : ∀ y, Monotone interval target (fun x => f x y))
    (monR : ∀ x, Monotone interval target (f x))
    (left : ∀ y {a b}, Le (f zero y) a → Lt a b → Le b (f one y) →
      CodedWindow (fun x => f x y) a b)
    (right : ∀ x {a b}, Le (f x zero) a → Lt a b → Le b (f x one) →
      CodedWindow (f x) a b) : JointContinuous f := by
  have lm (y) : MarkedRange interval target Mark.point (fun x => f x y) :=
    fun pa ab bq => (codedWindow_iff_mark (monL y)).mp (left y pa ab bq)
  have rm (x) : MarkedRange interval target Mark.point (f x) :=
    fun pa ab bq => (codedWindow_iff_mark (monR x)).mp (right x pa ab bq)
  exact (jointContinuous_iff_markedSections f monL monR
    (fun y => denseOfMarkedRange interval target (mark := Mark.point) (f := fun x => f x y) (lm y))
    (fun x => denseOfMarkedRange interval target (mark := Mark.point) (f := f x) (rm x))).mpr ⟨lm,rm⟩

private theorem tighterSide {x y : Point} {r k} (h : x.hi (r+k) < y.lo (r+k)+grid k) :
    ∀ j, x.hi ((r+k)+j)+grid j ≤ y.lo ((r+k)+j)+grid (k+j) := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    change x.hi (r+k+j+1)+(grid j+grid j) ≤ y.lo (r+k+j+1)+(grid (k+j)+grid (k+j))
    have dx := Nat.add_le_add (x.upperStep (r+k+j)) (Nat.le_refl (grid j+grid j))
    rw [reassoc] at dx
    have dy := Nat.add_le_add (y.lowerStep (r+k+j)) (Nat.le_refl (grid (k+j)+grid (k+j)))
    rw [reassoc] at dy
    exact Nat.le_trans dx (Nat.le_trans (Nat.add_le_add ih ih) dy)

private theorem moveSide {x y p q : Point} {r k} (xp : Equivalent x p) (yq : Equivalent y q)
    (h : x.hi (r+k) < y.lo (r+k)+grid k) :
    p.hi (r+(k+3)) < q.lo (r+(k+3))+grid (k+3) := by
  let n := r+k+3
  have t := tighterSide h 3
  have hx : p.hi n ≤ x.hi n + 2 :=
    Nat.le_trans (p.narrow n) (Nat.add_le_add_right (sameLevelLe xp.2 n) _)
  have hy : y.lo n ≤ q.lo n + 2 := Nat.le_trans (sameLevelLe yq.1 n) (q.narrow n)
  have endp := Nat.le_trans t (Nat.add_le_add_right hy (grid (k+3)))
  have swap : (q.lo n+2)+grid (k+3) = (q.lo n+grid (k+3))+2 := by
    rw [Nat.add_assoc, Nat.add_comm 2 (grid (k+3)), ←Nat.add_assoc]
  rw [swap] at endp
  have mid : x.hi n+6 ≤ q.lo n+grid (k+3) := cancelRight (c := 2) endp
  have small : p.hi n < q.lo n+grid (k+3) :=
    Nat.lt_of_le_of_lt hx (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))) mid)
  rw [← Nat.add_assoc]
  exact small

theorem ball_respects_names {x y p q : Point} (xp : Equivalent x p) (yq : Equivalent y q) {r} :
    Ball r x y ↔ Ball r p q := by
  constructor
  · rintro ⟨k,xy,yx⟩
    exact ⟨k+3,moveSide xp yq xy,moveSide yq xp yx⟩
  · rintro ⟨k,pq,qp⟩
    exact ⟨k+3,moveSide ⟨xp.2,xp.1⟩ ⟨yq.2,yq.1⟩ pq,moveSide ⟨yq.2,yq.1⟩ ⟨xp.2,xp.1⟩ qp⟩

private theorem strongerSide {x y : Point} {r k s} (h : x.hi (r+k) < y.lo (r+k)+grid k)
    (ks : k≤s) : x.hi (r+s) < y.lo (r+s)+grid s := by
  obtain ⟨j,e⟩ := Nat.le.dest ks
  cases e
  rw [← Nat.add_assoc]
  have t := tighterSide h j
  have gp : 1 ≤ grid j := by
    clear t ks
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.add_le_add_left gp _) t

/-- Dyadic triangle inequality. -/
theorem ballTriangle {x y z : Point} {r} (xy : Ball (r+1) x y) (yz : Ball (r+1) y z) :
    Ball r x z := by
  obtain ⟨i,xy,yx⟩ := xy
  obtain ⟨j,yz,zy⟩ := yz
  let k := i+j
  have toN {a b c : Point} (p : a.hi (r+1+k)<b.lo (r+1+k)+grid k)
      (q : b.hi (r+1+k)<c.lo (r+1+k)+grid k) :
      a.hi (r+(k+1)) < c.lo (r+(k+1))+grid (k+1) := by
    have t := Nat.lt_of_lt_of_le p (Nat.add_le_add_right (b.ordered _) _)
    have u := Nat.lt_of_lt_of_le t (Nat.add_le_add_right (Nat.le_of_lt q) (grid k))
    rw [Nat.succ_add, Nat.add_assoc] at u
    exact u
  exact ⟨k+1,toN (strongerSide xy (Nat.le_add_right _ _)) (strongerSide yz (Nat.le_add_left _ _)),
    toN (strongerSide zy (Nat.le_add_left _ _)) (strongerSide yx (Nat.le_add_right _ _))⟩

end Edition.PositiveSection.Dyadic

#print axioms Edition.PositiveSection.Dyadic.grid
#print axioms Edition.PositiveSection.Dyadic.Point
#print axioms Edition.PositiveSection.Dyadic.Lt
#print axioms Edition.PositiveSection.Dyadic.Le
#print axioms Edition.PositiveSection.Dyadic.Ball
#print axioms Edition.PositiveSection.Dyadic.sameLevelLe
#print axioms Edition.PositiveSection.Dyadic.zero
#print axioms Edition.PositiveSection.Dyadic.one
#print axioms Edition.PositiveSection.Dyadic.interval
#print axioms Edition.PositiveSection.Dyadic.ballSelf
#print axioms Edition.PositiveSection.Dyadic.ballSymm
#print axioms Edition.PositiveSection.Dyadic.lowerBarrier
#print axioms Edition.PositiveSection.Dyadic.upperBarrier
#print axioms Edition.PositiveSection.Dyadic.nearOrApart
#print axioms Edition.PositiveSection.Dyadic.RayPullback
#print axioms Edition.PositiveSection.Dyadic.rayPullback_iff_reflect
#print axioms Edition.PositiveSection.Dyadic.jointWindow
#print axioms Edition.PositiveSection.Dyadic.Mark
#print axioms Edition.PositiveSection.Dyadic.Code
#print axioms Edition.PositiveSection.Dyadic.decode
#print axioms Edition.PositiveSection.Dyadic.codeAt
#print axioms Edition.PositiveSection.Dyadic.gridPoint
#print axioms Edition.PositiveSection.Dyadic.compareMarks
#print axioms Edition.PositiveSection.Dyadic.markBetween
#print axioms Edition.PositiveSection.Dyadic.target
#print axioms Edition.PositiveSection.Dyadic.ballWeaken
#print axioms Edition.PositiveSection.Dyadic.markInBall
#print axioms Edition.PositiveSection.Dyadic.markedRange_iff_reflect
#print axioms Edition.PositiveSection.Dyadic.Continuous
#print axioms Edition.PositiveSection.Dyadic.continuous_iff_reflect
#print axioms Edition.PositiveSection.Dyadic.continuous_iff_markedRange
#print axioms Edition.PositiveSection.Dyadic.JointContinuous
#print axioms Edition.PositiveSection.Dyadic.jointContinuousOfReflect
#print axioms Edition.PositiveSection.Dyadic.jointContinuous_iff_markedSections
#print axioms Edition.PositiveSection.Dyadic.Equivalent
#print axioms Edition.PositiveSection.Dyadic.equivalent_iff_allBalls
#print axioms Edition.PositiveSection.Dyadic.monotone_respects_names
#print axioms Edition.PositiveSection.Dyadic.dnMarkedWindow
#print axioms Edition.PositiveSection.Dyadic.codeExact
#print axioms Edition.PositiveSection.Dyadic.CodedWindow
#print axioms Edition.PositiveSection.Dyadic.codedWindow_iff_mark
#print axioms Edition.PositiveSection.Dyadic.dnCodedWindow
#print axioms Edition.PositiveSection.Dyadic.continuous_iff_codedWindows
#print axioms Edition.PositiveSection.Dyadic.jointContinuousOfCodedWindows
#print axioms Edition.PositiveSection.Dyadic.ball_respects_names
#print axioms Edition.PositiveSection.Dyadic.ballTriangle
