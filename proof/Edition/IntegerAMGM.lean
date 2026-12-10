import Edition.NatArithmetic

namespace Edition.IntegerAMGM

private theorem mul_swap (a b c : Nat) : a * (b*c) = b*(a*c) :=
  (Arithmetic.mul_assoc a b c).symm.trans
    ((congrArg (· * c) (Nat.mul_comm a b)).trans (Arithmetic.mul_assoc b a c))

private theorem add_cancel_left {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c :=
  Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a))

private theorem decompose {a b : Nat} (h : a ≤ b) : ∃ n, b = a + n := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨k,e⟩ := ih
    exact ⟨k+1,congrArg Nat.succ e⟩

/-- Peel out a matching occurrence, keeping the exact additive and multiplicative accounts. -/
private theorem find_or {P : Nat → Prop} [DecidablePred P] (xs : List Nat) :
    (∀ x, x ∈ xs → ¬ P x) ∨
    ∃ (x : Nat) (ys : List Nat), P x ∧ x ∈ xs ∧ xs.length = ys.length + 1 ∧ xs.sum = x + ys.sum ∧ xs.prod = x * ys.prod := by
  induction xs with
  | nil => exact Or.inl (fun _ hm => nomatch hm)
  | cons a xs ih =>
    by_cases h : P a
    · exact Or.inr ⟨a,xs,h,.head _,rfl,rfl,rfl⟩
    · cases ih with
      | inl all =>
        apply Or.inl
        intro x hx
        cases hx with
        | head => exact h
        | tail _ hm => exact all _ hm
      | inr pos =>
        obtain ⟨x,ys,hx,mem,sz,sm,pd⟩ := pos
        apply Or.inr
        exact ⟨x,a::ys,hx,.tail _ mem,congrArg Nat.succ sz,
          (congrArg (a + ·) sm).trans (Nat.add_left_comm a x _),
          (congrArg (a * ·) pd).trans (mul_swap a x _)⟩

private theorem sum_lower (xs : List Nat) (T : Nat) (big : ∀ x, x ∈ xs → T ≤ x) :
    xs.length * T ≤ xs.sum := by
  induction xs with
  | nil => exact (Nat.zero_mul T) ▸ Nat.le_refl 0
  | cons x xs ih =>
    have step := Nat.add_le_add (big x (.head _)) (ih (fun _ hm => big _ (.tail _ hm)))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length*T) T]
    exact step

private theorem pow_head (T n : Nat) : T * T^n = T^(n+1) :=
  (Nat.mul_comm T _).trans (Nat.pow_succ T n).symm

private theorem uniform_product (xs : List Nat) (T : Nat) (all : ∀ x, x ∈ xs → x = T) :
    xs.prod = T^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact ((congrArg (· * xs.prod) (all x (.head _))).trans (congrArg (T * ·) (ih (fun _ hm => all _ (.tail _ hm))))).trans
      (pow_head T _)

private theorem bounded (xs : List Nat) {T : Nat} (hT : 0 < T)
    (small : ∀ x, x ∈ xs → x ≤ T) :
    xs.prod ≤ T^xs.length ∧ (xs.prod = T^xs.length → ∀ x, x ∈ xs → x = T) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,fun _ _ hm => nomatch hm⟩
  | cons x xs ih =>
    have hx := small x (.head _)
    obtain ⟨tailLe,tailOnly⟩ := ih (fun _ hm => small _ (.tail _ hm))
    rw [List.length_cons,List.prod_cons,← pow_head]
    refine ⟨Nat.mul_le_mul hx tailLe,?_⟩
    intro equal
    have xT : x = T := by
      by_cases e : x = T
      · exact e
      · have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_ne hx e) (Nat.pow_pos hT (n := xs.length))
        exact (Nat.not_lt_of_ge (Nat.le_of_eq equal.symm) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x tailLe) lt)).elim
    have tailEq : xs.prod = T^xs.length := by
      by_cases e : xs.prod = T^xs.length
      · exact e
      · have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne tailLe e) hT
        have e' : T*xs.prod = T*T^xs.length := xT ▸ equal
        exact (Nat.not_lt_of_ge (Nat.le_of_eq e'.symm) lt).elim
    intro z hz
    cases hz with
    | head => exact xT
    | tail _ hm => exact tailOnly tailEq z hm

/-- If y<T<x=T+d, exchanging the pair for T,y+d strictly increases their product. -/
private theorem mix {y T d : Nat} (hy : y < T) (hd : 0 < d) :
    (T+d)*y < T*(y+d) := by
  rw [Nat.mul_comm (T+d) y,Nat.mul_add,Nat.mul_add,Nat.mul_comm y T]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hy hd) _

private theorem bounds (n : Nat) {T : Nat} (hT : 0 < T) : ∀ (xs : List Nat),
    xs.length ≤ n → xs.sum ≤ xs.length*T →
    xs.prod ≤ T^xs.length ∧ (xs.prod = T^xs.length → ∀ x, x ∈ xs → x = T) := by
  induction n with
  | zero =>
    intro xs size _
    cases xs with
    | nil => exact ⟨Nat.le_refl _,fun _ _ hm => nomatch hm⟩
    | cons _ _ => exact (Nat.not_succ_le_zero _ size).elim
  | succ n ih =>
    intro xs size total
    cases find_or (P := fun x => T < x) xs with
    | inl small => exact bounded xs hT (fun x hx => Nat.le_of_not_gt (small x hx))
    | inr high =>
      obtain ⟨x,rest,hx,_,len,sm,pd⟩ := high
      cases find_or (P := fun y => y < T) rest with
      | inl all =>
        have lo := sum_lower rest T (fun y hy => Nat.le_of_not_gt (all y hy))
        have strict := Nat.add_lt_add_of_lt_of_le hx lo
        rw [len,sm,Nat.succ_mul,Nat.add_comm (rest.length*T) T] at total
        exact (Nat.not_lt_of_ge total strict).elim
      | inr low =>
        obtain ⟨y,zs,hy,_,restLen,restSum,restProd⟩ := low
        obtain ⟨d,dx⟩ := decompose (Nat.le_of_lt hx)
        have hd : 0 < d := by
          cases d with
          | zero => exact (Nat.lt_irrefl T (Eq.mp (congrArg (fun b => T < b) dx) hx)).elim
          | succ _ => exact Nat.zero_lt_succ _
        let next := (y+d)::zs
        have nextLen : xs.length = next.length + 1 := len.trans (congrArg Nat.succ restLen)
        have account : xs.sum = T+next.sum := calc
          xs.sum = x + (y + zs.sum) := sm.trans (congrArg (x + ·) restSum)
          _ = (T+d) + (y + zs.sum) := congrArg (· + (y + zs.sum)) dx
          _ = T + (d + (y + zs.sum)) := Nat.add_assoc _ _ _
          _ = T + (y + (d + zs.sum)) := congrArg (T + ·) (Nat.add_left_comm _ _ _)
          _ = T + next.sum := congrArg (T + ·) (Nat.add_assoc _ _ _).symm
        have nextTotal : next.sum ≤ next.length*T := by
          rw [account,nextLen,Nat.succ_mul,Nat.add_comm (next.length*T) T] at total
          exact add_cancel_left total
        have ns : next.length ≤ n := Nat.le_of_succ_le_succ (Eq.mp (congrArg (fun k => k ≤ n+1) nextLen) size)
        have nextLe := (ih next ns nextTotal).1
        have upper : T*next.prod ≤ T^xs.length := (nextLen ▸ ((pow_head T next.length) ▸ Nat.mul_le_mul_left T nextLe))
        have prodXs : xs.prod = ((T+d)*y)*zs.prod :=
          pd.trans ((congrArg (x * ·) restProd).trans
            ((Arithmetic.mul_assoc x y zs.prod).symm.trans (congrArg (fun a => (a*y)*zs.prod) dx)))
        have prodNext : (T*(y+d))*zs.prod = T*next.prod := Arithmetic.mul_assoc _ _ _
        have strict : xs.prod < T^xs.length := by
          by_cases hz : zs.prod = 0
          · rw [prodXs,hz,Nat.mul_zero]
            exact Nat.pow_pos hT
          · have pos : 0 < zs.prod := Nat.pos_of_ne_zero hz
            have step := Nat.mul_lt_mul_of_pos_right (mix hy hd) pos
            rw [← prodXs,prodNext] at step
            exact Nat.lt_of_lt_of_le step upper
        exact ⟨Nat.le_of_lt strict,fun e => (Nat.lt_irrefl _ (e ▸ strict)).elim⟩

theorem arithmetic_geometric (xs : List Nat) {T : Nat} (hT : 0 < T)
    (h : xs.sum ≤ xs.length*T) :
    xs.prod ≤ T^xs.length ∧ (xs.prod = T^xs.length ↔ ∀ x, x ∈ xs → x=T) :=
  let proof := bounds xs.length hT xs (Nat.le_refl _) h
  ⟨proof.1, proof.2,uniform_product xs T⟩

end Edition.IntegerAMGM

#print axioms Edition.IntegerAMGM.arithmetic_geometric
