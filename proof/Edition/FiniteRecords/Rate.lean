import Edition.FiniteRecords.NativeTree
set_option genInjectivity false
namespace Rate
open NativeTree

theorem cancelAdd {a b : Nat} (c : Nat) (h : a+c ≤ b+c) : a≤b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem squareBridge (x d : Nat) :
    (x+(x+d))*(x+(x+d)) = (x+x)*((x+d)+(x+d)) + d*d := by
  have reassoc : (x+d)+(x+d) = ((x+x)+d)+d := by
    rw [Nat.add_assoc x d (x+d), Nat.add_left_comm d x d, ← Nat.add_assoc x x (d+d), ← Nat.add_assoc]
  calc
    _ = ((x+x)+d)*((x+x)+d) := by rw [Nat.add_assoc]
    _ = (x+x)*((x+x)+d) + (d*(x+x)+d*d) := by
      rw [add_mul0, mul_add0 d]
    _ = (x+x)*(((x+x)+d)+d) + d*d := by
      rw [mul_add0 (x+x) ((x+x)+d) d, Nat.mul_comm d (x+x), ← Nat.add_assoc]
    _ = _ := by rw [reassoc]

theorem squareSuccessor (t : Nat) :
    (t+1)*(t+1) = t*t + (t+t+1) := by
  rw [add_mul0, mul_add0, Nat.mul_one, Nat.one_mul, Nat.add_assoc, Nat.add_assoc]

theorem pairBounds {p q : Nat} (l : Nat) (h : p≤q) :
    (2*l*p)*(2*l*q) ≤ (l*(p+q))*(l*(p+q)) := by
  obtain ⟨d,hd⟩ := Nat.le.dest h
  have e : l*q = l*p+l*d := (congrArg (Nat.mul l) hd.symm).trans (mul_add0 _ _ _)
  have two (r : Nat) : 2*l*r=l*r+l*r := by
    rw [mul_assoc0, Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]
  rw [two p,two q,mul_add0 l p q,e,squareBridge]
  exact Nat.le_add_right _ _

theorem shavedBounds {p q : Nat} (l : Nat) (hpq : p<q)
    (enough : (p+q)+(p+q) ≤ l) :
    (2*l*p)*(2*l*q) ≤ (l*(p+q)).pred*(l*(p+q)).pred := by
  obtain ⟨d,hd⟩ := Nat.le.dest hpq
  have hh : p+(d+1)=q := by rw [Nat.add_succ, ← Nat.succ_add]; exact hd
  have e : l*q = l*p+l*(d+1) :=
    (congrArg (Nat.mul l) hh.symm).trans (mul_add0 _ _ _)
  let S := l*(p+q)
  let W := S.pred
  have pos : 0<S := Nat.mul_pos (Nat.lt_of_lt_of_le
    (Nat.add_pos_right _ (Nat.add_pos_right p (Nat.lt_of_le_of_lt (Nat.zero_le p) hpq))) enough)
    (Nat.add_pos_right p (Nat.lt_of_le_of_lt (Nat.zero_le p) hpq))
  have s : W+1=S := Nat.succ_pred_eq_of_pos pos
  have hdecay : W+W+1 ≤ (l*(d+1))*(l*(d+1)) := by
    have eW : W+W+1 ≤ (W+1)+(W+1) := by
      have z : W+W+1+1 = (W+1)+(W+1) := by rw [Nat.add_assoc W W 1, Nat.add_assoc W (W+1) 1, Nat.add_left_comm W 1 1, ← Nat.add_assoc W 1 (W+1)]
      exact z ▸ Nat.le_add_right (W+W+1) 1
    apply Nat.le_trans eW
    rw [s]
    change l*(p+q)+l*(p+q) ≤ _
    rw [← mul_add0]
    exact Nat.le_trans (Nat.mul_le_mul_left l enough)
      (Nat.mul_self_le_mul_self (Nat.le_mul_of_pos_right l (Nat.succ_pos d)))
  have two (r : Nat) : 2*l*r=l*r+l*r := by
    rw [mul_assoc0, Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]
  apply cancelAdd ((l*(d+1))*(l*(d+1)))
  calc
    (2*l*p)*(2*l*q)+(l*(d+1))*(l*(d+1)) = S*S := by
      rw [two p,two q]
      change _ = (l*(p+q))*(l*(p+q))
      rw [mul_add0 l p q,e,squareBridge]
    _ = W*W+(W+W+1) := by rw [← s,squareSuccessor]
    _ ≤ _ := Nat.add_le_add_left hdecay _

def probe (l p q : Nat) : Nat :=
  if p = q then l*(p+q) else (l*(p+q)).pred

theorem probe_le (l p q : Nat) : probe l p q ≤ l*(p+q) := by
  unfold probe
  split
  · exact Nat.le_refl _
  · exact Nat.pred_le _

theorem probe_lt (l p q : Nat) (hl : 0<l) (h : p ≠ q) :
    probe l p q < l*(p+q) := by
  unfold probe
  rw [ite_eq_right h]
  have hpq : 0 < p+q := by
    cases p with
    | succ p => exact Nat.add_pos_left (Nat.succ_pos p) q
    | zero =>
      cases q with
      | zero => exact False.elim (h rfl)
      | succ q => exact Nat.add_pos_right 0 (Nat.succ_pos q)
  exact Nat.pred_lt (Nat.ne_of_gt (Nat.mul_pos hl hpq))

theorem probe_bound (l p q : Nat) (enough : (p+q)+(p+q) ≤ l) :
    (2*l*p)*(2*l*q) ≤ probe l p q * probe l p q := by
  unfold probe
  split
  · rename_i same
    exact pairBounds l (Nat.le_of_eq same)
  · rename_i distinct
    cases Nat.lt_or_ge p q with
    | inl hpq => exact shavedBounds l hpq enough
    | inr hqp =>
      have hs : q<p := Nat.lt_of_le_of_ne hqp (Ne.symm distinct)
      rw [Nat.mul_comm (2*l*p), Nat.add_comm p q]
      exact shavedBounds l hs (by rw [Nat.add_comm q p]; exact enough)

theorem sum_upper {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : sum f xs ≤ sum g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
      exact Nat.add_le_add (h a List.mem_cons_self)
        (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem sum_strict {A : Type} (xs : List A) (f g : A → Nat) (atW : A)
    (m : atW ∈ xs) (strict : f atW < g atW)
    (h : ∀ a ∈ xs, f a ≤ g a) : sum f xs < sum g xs := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
     cases m with
     | head =>
       exact Nat.add_lt_add_of_lt_of_le strict
         (sum_upper xs f g (fun z hz => h z (List.mem_cons_of_mem _ hz)))
     | tail _ hm =>
       exact Nat.add_lt_add_of_le_of_lt (h a List.mem_cons_self)
         (ih hm (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem sum_linear {A : Type} (xs : List A) (p q : A → Nat) (l : Nat) :
    sum (fun a => l*(p a + q a)) xs = l*(sum p xs+sum q xs) := by
  induction xs with
  | nil => exact (Nat.mul_zero l).symm
  | cons a xs ih =>
    change l*(p a+q a)+sum (fun a => l*(p a+q a)) xs = l*((p a+sum p xs)+(q a+sum q xs))
    rw [ih, ← mul_add0, Nat.add_assoc (p a) (q a), Nat.add_left_comm (q a) (sum p xs), ← Nat.add_assoc]

theorem normalized_overlap {A : Type} (xs : List A) (p q : A → Nat) (B l : Nat)
    (pSum : sum p xs = B) (qSum : sum q xs = B)
    (lpos : 0 < l) (a : A) (m : a ∈ xs) (different : p a ≠ q a) :
    sum (fun z => probe l (p z) (q z)) xs < 2*l*B := by
  have h := sum_strict xs (fun z => probe l (p z) (q z))
    (fun z => l*(p z+q z)) a m (probe_lt l (p a) (q a) lpos different)
    (fun z _ => probe_le l _ _)
  rw [sum_linear, pSum, qSum] at h
  have eq : 2*l*B = l*(B+B) := by
    rw [mul_assoc0, Nat.mul_comm 2 (l*B), Nat.mul_succ, Nat.mul_one, mul_add0]
  exact eq.symm ▸ h

def resolution (B : Nat) : Nat :=
  (B+B)+(B+B)+1

theorem scaled_overlap {A : Type} (xs : List A) (p q : A → Nat) (B : Nat)
    (pSum : sum p xs = B) (qSum : sum q xs = B)
    (pBound : ∀ a, p a ≤ B) (qBound : ∀ a, q a ≤ B)
    (a : A) (m : a ∈ xs) (different : p a ≠ q a) :
    let l := resolution B
    let t := fun z => probe l (p z) (q z)
    (∀ z, (2*l*p z)*(2*l*q z) ≤ t z*t z) ∧ sum t xs < 2*l*B := by
  dsimp only
  constructor
  · intro z
    apply probe_bound
    exact Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (pBound z) (qBound z)) (Nat.add_le_add (pBound z) (qBound z)))
      (Nat.le_add_right _ 1)
  · exact normalized_overlap xs p q B (resolution B) pSum qSum (Nat.succ_pos _) a m different

#print axioms scaled_overlap
#print axioms probe_bound
#print axioms normalized_overlap
#print axioms squareBridge
#print axioms squareSuccessor
#print axioms pairBounds
#print axioms shavedBounds
end Rate
