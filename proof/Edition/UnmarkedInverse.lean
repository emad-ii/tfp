import Edition.PositiveSectionMetric
set_option genInjectivity false
namespace Edition.UnmarkedInverse
open PositiveSection.Dyadic

/-- Effective, terminating search from a mere existence of a successful
decidable test. The input proof only supplies accessibility. -/
private def SearchRel (P : Nat → Prop) (m n : Nat) := m=n+1 ∧ ¬ P n

private theorem scanAccess (P : Nat → Prop) (n d : Nat) (hit : P (n+d)) :
    Acc (SearchRel P) n := by
  induction d generalizing n with
  | zero =>
    exact Acc.intro _ (fun _ h => False.elim (h.2 hit))
  | succ d ih =>
    refine Acc.intro _ (fun m h => ?_)
    rw [h.1]
    exact ih (n+1) (by rw [Nat.succ_add]; exact hit)

private def scan (P : Nat → Prop) [DecidablePred P] (n : Nat) (a : Acc (SearchRel P) n) :
    {k // P k} :=
  Acc.rec (motive := fun _ _ => {k // P k})
    (fun i _ ih => if yes : P i then ⟨i,yes⟩ else ih (i+1) ⟨rfl,yes⟩) a

def searchDigit (P : Nat → Prop) [DecidablePred P] (hit : ∃ k,P k) : {k // P k} :=
  scan P 0 (by obtain ⟨k,h⟩ := hit; exact scanAccess P 0 k (by rw [Nat.zero_add]; exact h))

/-- Strong cotransitivity produces executable comparison data here since
both disjuncts are searches for finite successful digit tests. -/
def locateDigit {a b : Point} (ab : Lt a b) (y : Point) : Sum (PLift (Lt a y)) (PLift (Lt y b)) := by
  let P := fun n => a.hi n < y.lo n ∨ y.hi n < b.lo n
  have h : ∃ n,P n := by
    rcases target.locate ab y with ⟨n,hn⟩ | ⟨n,hn⟩
    · exact ⟨n,Or.inl hn⟩
    · exact ⟨n,Or.inr hn⟩
  have dec : DecidablePred P := fun n => inferInstanceAs (Decidable (_ ∨ _))
  let d := @searchDigit P dec h
  if left : a.hi d.val < y.lo d.val then exact .inl ⟨d.val,left⟩
  else exact .inr ⟨d.val,d.property.resolve_left left⟩

def Exact (p : Point) (k v : Nat) := p.lo k=v ∧ p.hi k=v

private theorem cancelRight {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem subBack (v a : Nat) (h : a≤v) : v-a+a=v := by
  induction a generalizing v with
  | zero => exact rfl
  | succ a ih =>
    cases v with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ v =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih v (Nat.le_of_succ_le_succ h))

private theorem remBound {v a : Nat} (h : a≤v) (b : v≤a+a) : v-a≤a :=
  cancelRight (c := a) (by rw [subBack v a h]; exact b)

private def gridCode : (k v : Nat) → v≤grid k → Code
  | 0,0,_ => .zero
  | 0,_+1,_ => .one
  | k+1,v,bound =>
    if h : v≤grid k then .lower (gridCode k v h)
    else .upper (gridCode k (v-grid k) (by
      exact remBound (Nat.le_of_not_ge h) bound))

private theorem gridCode_exact (k v : Nat) (bound : v≤grid k) :
    Exact (decode (gridCode k v bound)) k v := by
  induction k generalizing v with
  | zero =>
    cases v with
    | zero => exact ⟨rfl,rfl⟩
    | succ v =>
      have e := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ bound)
      cases e
      exact ⟨rfl,rfl⟩
  | succ k ih =>
    by_cases h : v≤grid k
    · simp only [gridCode,dite_eq_left h]
      obtain ⟨l,r⟩ := ih v h
      exact ⟨l,r⟩
    · simp only [gridCode,dite_eq_right h]
      have hb : v-grid k≤grid k := remBound (Nat.le_of_not_ge h) bound
      obtain ⟨l,r⟩ := ih (v-grid k) hb
      have e := subBack v (grid k) (Nat.le_of_not_ge h)
      exact ⟨(congrArg (·+grid k) l).trans e,(congrArg (·+grid k) r).trans e⟩

def dyadic (k v : Nat) (bound : v≤grid k) := decode (gridCode k v bound)

theorem dyadic_exact (k v : Nat) (bound : v≤grid k) : Exact (dyadic k v bound) k v :=
  gridCode_exact k v bound
private theorem doubled {p : Point} {k v} (a : Exact p k v) : Exact p (k+1) (v+v) := by
  have low := p.lowerStep k
  have high := p.upperStep k
  rw [a.1] at low
  rw [a.2] at high
  exact ⟨Nat.le_antisymm (Nat.le_trans (p.ordered _) high) low,
    Nat.le_antisymm high (Nat.le_trans low (p.ordered _))⟩

def Increasing (f : Point → Point) : Prop := ∀ {x y}, Lt x y → Lt (f x) (f y)

private structure Bracket (f : Point → Point) (y : Point) (k : Nat) where
  l : Nat
  r : Nat
  x : Point
  z : Point
  lx : Exact x k l
  rz : Exact z k r
  left : Le (f x) y
  right : Le y (f z)
  ordered : l≤r
  width : r≤l+2

private def Step {f : Point → Point} {y : Point} {k : Nat} (B : Bracket f y k) :=
  {N : Bracket f y (k+1) // B.l+B.l≤N.l ∧ N.r≤B.r+B.r}

private def next {f : Point → Point} (inc : Increasing f) {y : Point} {k : Nat}
    (B : Bracket f y k) : Step B := by
  let l := B.l+B.l
  let r := B.r+B.r
  have lo := doubled B.lx
  have hi := doubled B.rz
  have ordered : l≤r := Nat.add_le_add B.ordered B.ordered
  if short : r≤l+2 then
    exact ⟨⟨l,r,B.x,B.z,lo,hi,B.left,B.right,ordered,short⟩,Nat.le_refl _,Nat.le_refl _⟩
  else
    have dbl (i : Nat) : (i+1)+(i+1)=(i+i)+2 := by rw [Nat.succ_add,Nat.add_succ]
    have wide : ¬ B.r≤B.l+1 := fun h => short ((dbl B.l) ▸ Nat.add_le_add h h)
    have endEq : B.r=B.l+2 := Nat.le_antisymm B.width (Nat.lt_of_not_ge wide)
    have e : r=l+4 := by
      change B.r+B.r=(B.l+B.l)+4
      rw [endEq, dbl, dbl]
    have vb : r≤grid (k+1) := by change B.r+B.r≤_; rw [← hi.2]; exact B.z.bounded _
    have b₁ : l+1≤grid (k+1) := Nat.le_trans (show l+1≤r by rw [e]; exact Nat.le_add_right (l+1) 3) vb
    have b₂ : l+2≤grid (k+1) := Nat.le_trans (show l+2≤r by rw [e]; exact Nat.le_add_right (l+2) 2) vb
    have b₃ : l+3≤grid (k+1) := Nat.le_trans (show l+3≤r by rw [e]; exact Nat.le_succ _) vb
    let p := dyadic (k+1) (l+1) b₁
    let q := dyadic (k+1) (l+2) b₂
    let s := dyadic (k+1) (l+3) b₃
    have hp := dyadic_exact (k+1) (l+1) b₁
    have hq := dyadic_exact (k+1) (l+2) b₂
    have hs := dyadic_exact (k+1) (l+3) b₃
    have pq : Lt p q := ⟨k+1,by change (dyadic _ _ _).hi _ < (dyadic _ _ _).lo _; rw [hp.2,hq.1]; exact Nat.lt_succ_self _⟩
    have qs : Lt q s := ⟨k+1,by change (dyadic _ _ _).hi _ < (dyadic _ _ _).lo _; rw [hq.2,hs.1]; exact Nat.lt_succ_self _⟩
    match locateDigit (inc pq) y with
    | .inr upper =>
      exact ⟨⟨l,l+2,B.x,q,lo,hq,B.left,interval.weak upper.down,Nat.le_add_right _ _,Nat.le_refl _⟩,
        Nat.le_refl _,(by change l+2≤r; rw [e]; exact Nat.le_add_right (l+2) 2)⟩
    | .inl lower =>
      match locateDigit (inc qs) y with
      | .inr upper =>
        exact ⟨⟨l+1,l+3,p,s,hp,hs,interval.weak lower.down,interval.weak upper.down,
          Nat.le_add_right (l+1) 2,Nat.le_refl _⟩,Nat.le_succ _,
            (by change l+3≤r; rw [e]; exact Nat.le_succ _)⟩
      | .inl lower' =>
        exact ⟨⟨l+2,r,q,B.z,hq,hi,interval.weak lower'.down,B.right,
          (by rw [e]; exact Nat.le_add_right (l+2) 2),Nat.le_of_eq e⟩,
          Nat.le_add_right _ _,Nat.le_refl _⟩

private def stages {f : Point → Point} (inc : Increasing f) (y : Point)
    (low : Le (f zero) y) (high : Le y (f one)) : (k : Nat) → Bracket f y k
  | 0 => ⟨0,1,zero,one,⟨rfl,rfl⟩,⟨rfl,rfl⟩,low,high,Nat.zero_le _,Nat.le_succ _⟩
  | k+1 => (next inc (stages inc y low high k)).val

/-- An actual name produced by refinement of overlapping dyadic brackets.
The function itself requires no continuity; the inverse equation uses it. -/
def inverseName (f : Point → Point) (inc : Increasing f) (y : Point)
    (low : Le (f zero) y) (high : Le y (f one)) : Point where
  lo := fun k => (stages inc y low high k).l
  hi := fun k => (stages inc y low high k).r
  ordered := fun k => (stages inc y low high k).ordered
  narrow := fun k => (stages inc y low high k).width
  bounded := fun k => (stages inc y low high k).rz.2 ▸ (stages inc y low high k).z.bounded k
  lowerStep := fun k => (next inc (stages inc y low high k)).property.1
  upperStep := fun k => (next inc (stages inc y low high k)).property.2

private theorem closeEndpoints {f : Point → Point} (inc : Increasing f) (y : Point)
    (low : Le (f zero) y) (high : Le y (f one)) (m : Nat) :
    let B := stages inc y low high (m+2)
    let x := inverseName f inc y low high
    Ball m x B.x ∧ Ball m x B.z := by
  let B := stages inc y low high (m+2)
  have gap : B.r < B.l+grid 2 := Nat.lt_of_le_of_lt B.width (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  have lself : B.l < B.l+grid 2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right (B.l+1) 3)
  have rself : B.r < B.r+grid 2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right (B.r+1) 3)
  constructor
  · refine ⟨2,?_,?_⟩
    · change B.r < B.x.lo (m+2) + grid 2
      rw [B.lx.1]; exact gap
    · change B.x.hi (m+2) < B.l + grid 2
      rw [B.lx.2]; exact lself
  · refine ⟨2,?_,?_⟩
    · change B.r < B.z.lo (m+2) + grid 2
      rw [B.rz.1]; exact rself
    · change B.z.hi (m+2) < B.l + grid 2
      rw [B.rz.2]; exact gap

theorem inverse_spec (f : Point → Point) (inc : Increasing f) (cont : Continuous f)
    (y : Point) (low : Le (f zero) y) (high : Le y (f one)) :
    Equivalent (f (inverseName f inc y low high)) y := by
  let x := inverseName f inc y low high
  constructor
  · rintro ⟨k,bad⟩
    obtain ⟨m,keep⟩ := cont x k
    let B := stages inc y low high (m+2)
    have near := (closeEndpoints inc y low high m).1
    exact B.left (lowerBarrier bad (Nat.le_refl k) (keep B.x near))
  · rintro ⟨k,bad⟩
    obtain ⟨m,keep⟩ := cont x k
    let B := stages inc y low high (m+2)
    have near := (closeEndpoints inc y low high m).2
    exact B.right (upperBarrier bad (Nat.le_refl k) (keep B.z near))

theorem inverse_unique {f : Point → Point} (inc : Increasing f) {x z : Point}
    (same : Equivalent (f x) (f z)) : Equivalent x z :=
  ⟨fun h => same.1 (inc h), fun h => same.2 (inc h)⟩
end Edition.UnmarkedInverse

#print axioms Edition.UnmarkedInverse.searchDigit
#print axioms Edition.UnmarkedInverse.locateDigit
#print axioms Edition.UnmarkedInverse.Exact
#print axioms Edition.UnmarkedInverse.dyadic
#print axioms Edition.UnmarkedInverse.dyadic_exact
#print axioms Edition.UnmarkedInverse.Increasing
#print axioms Edition.UnmarkedInverse.inverseName
#print axioms Edition.UnmarkedInverse.inverse_spec
#print axioms Edition.UnmarkedInverse.inverse_unique
