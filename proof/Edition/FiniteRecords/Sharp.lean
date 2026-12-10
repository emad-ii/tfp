import Edition.FiniteRecords.Rate
set_option genInjectivity false
namespace Sharp
open Rate NativeTree
open Rate NativeTree

theorem mul_swap (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [mul_assoc0, ← mul_assoc0 b, Nat.mul_comm b c, mul_assoc0 c, ← mul_assoc0]

theorem square_loss (w k : Nat) :
    (w+k)*(w+k) = w*w + k*(w+(w+k)) := by
  rw [add_mul0, mul_add0 w w k, Nat.mul_comm w k, mul_add0 k w (w+k), Nat.add_assoc]

theorem add_sub_right (a b : Nat) : (a+b)-b=a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change Nat.succ (a+b) - Nat.succ b = a
    rw [Nat.succ_sub_succ_eq_sub]
    exact ih

theorem sub_add {a b : Nat} (h : b ≤ a) : (a-b)+b=a := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, Nat.add_comm b d, add_sub_right]

theorem discounted_bounds {p q : Nat} (l : Nat) (hle : p≤q)
    (enough : (p+q)+(p+q) ≤ l) :
    (2*l*p)*(2*l*q) ≤ (l*(p+q)-(q-p)*(q-p))*(l*(p+q)-(q-p)*(q-p)) := by
  obtain ⟨d,hd⟩ := Nat.le.dest hle
  have diff : q-p=d := by rw [← hd, Nat.add_comm p d, add_sub_right]
  rw [diff]
  let S := l*(p+q)
  let W := S-d*d
  change _ ≤ W*W
  have dp : d≤p+q := Nat.le_trans (hd ▸ Nat.le_add_left d p) (Nat.le_add_left q p)
  have dl : d≤l := Nat.le_trans dp (Nat.le_trans (Nat.le_add_right (p+q) (p+q)) enough)
  have eq : W+d*d=S := sub_add (Nat.mul_le_mul dl dp)
  have hW : W ≤ S := Nat.sub_le _ _
  have hLoss : d*d*(W+(W+d*d)) ≤ (l*d)*(l*d) := by
    rw [eq,mul_swap]
    rw [Nat.mul_comm (l*l)]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.add_le_add_right hW S)
    change l*(p+q)+l*(p+q) ≤ l*l
    rw [← mul_add0]
    exact Nat.mul_le_mul_left l enough
  have e : l*q = l*p+l*d := (congrArg (Nat.mul l) hd.symm).trans (mul_add0 _ _ _)
  have two (r : Nat) : 2*l*r=l*r+l*r := by
    rw [mul_assoc0, Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]
  apply cancelAdd ((l*d)*(l*d))
  calc
    (2*l*p)*(2*l*q)+(l*d)*(l*d) = S*S := by
      change _ = l*(p+q)*(l*(p+q))
      rw [two p,two q,mul_add0 l p q,e,squareBridge]
    _ = W*W+d*d*(W+(W+d*d)) := by rw [← eq,square_loss]
    _ ≤ _ := Nat.add_le_add_left hLoss _

#print axioms discounted_bounds
end Sharp
#print axioms Sharp.square_loss
namespace Sharp
open Rate NativeTree

def distance (p q : Nat) : Nat := (p-q)+(q-p)
def penalty (p q : Nat) : Nat := distance p q * distance p q
def discountedProbe (l p q : Nat) : Nat := l*(p+q)-penalty p q

theorem under_sub_zero {p q : Nat} (h : p≤q) : p-q=0 := by
  induction h with
  | refl =>
    have e := add_sub_right 0 p
    rw [Nat.zero_add] at e
    exact e
  | step h ih => rw [Nat.sub_succ, ih]; rfl

theorem distance_of_le {p q : Nat} (h : p≤q) : distance p q = q-p := by
  rw [distance,under_sub_zero h,Nat.zero_add]

theorem distance_le (p q : Nat) : distance p q ≤ p+q := by
  exact Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem distance_pos {p q : Nat} (h : p ≠ q) : 0 < distance p q := by
  have directional (x y : Nat) (xy : x<y) : 0 < y-x := by
    obtain ⟨d,hd⟩ := Nat.le.dest xy
    have eq : x+(d+1)=y := by rw [Nat.add_succ, ← Nat.succ_add]; exact hd
    rw [← eq, Nat.add_comm x (d+1), add_sub_right]
    exact Nat.succ_pos _
  cases Nat.lt_or_ge p q with
  | inl pq => rw [distance_of_le (Nat.le_of_lt pq)]; exact directional p q pq
  | inr qp =>
    rw [distance, under_sub_zero qp, Nat.add_zero]
    exact directional q p (Nat.lt_of_le_of_ne qp (Ne.symm h))

theorem discountedProbe_bound (l p q : Nat) (enough : (p+q)+(p+q) ≤ l) :
    (2*l*p)*(2*l*q) ≤ discountedProbe l p q * discountedProbe l p q := by
  cases Nat.le_total p q with
  | inl h => unfold discountedProbe penalty; rw [distance_of_le h]; exact discounted_bounds l h enough
  | inr h =>
    unfold discountedProbe penalty
    rw [distance,under_sub_zero h,Nat.add_zero,Nat.mul_comm (2*l*p),Nat.add_comm p q]
    exact discounted_bounds l h (by rw [Nat.add_comm q p]; exact enough)

theorem penalty_le (l p q : Nat) (enough : (p+q)+(p+q) ≤ l) :
    penalty p q ≤ l*(p+q) := by
  exact Nat.mul_le_mul (Nat.le_trans (distance_le p q)
    (Nat.le_trans (Nat.le_add_right (p+q) (p+q)) enough)) (distance_le p q)

theorem sum_additive {A : Type} (xs : List A) (f g : A → Nat) :
    sum f xs + sum g xs = sum (fun a => f a + g a) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a+sum f xs)+(g a+sum g xs) = (f a+g a)+sum (fun a => f a+g a) xs
    rw [← ih, Nat.add_assoc (f a), Nat.add_left_comm (sum f xs), ← Nat.add_assoc (f a)]

theorem sharpened_overlap {A : Type} (xs : List A) (p q : A → Nat) (B : Nat)
    (pSum : sum p xs = B) (qSum : sum q xs = B)
    (pBound : ∀ a, p a ≤ B) (qBound : ∀ a, q a ≤ B)
    (witness : A) (mem : witness ∈ xs) (different : p witness ≠ q witness) :
    let l := (B+B)+(B+B)
    let t := fun z => discountedProbe l (p z) (q z)
    (∀ z, (2*l*p z)*(2*l*q z) ≤ t z*t z) ∧
    (sum t xs + sum (fun z => penalty (p z) (q z)) xs = 2*l*B) ∧
    sum t xs < 2*l*B := by
  dsimp only
  let l := (B+B)+(B+B)
  let t := fun z => discountedProbe l (p z) (q z)
  let d := fun z => penalty (p z) (q z)
  have bound (z : A) : (p z+q z)+(p z+q z) ≤ l :=
    Nat.add_le_add (Nat.add_le_add (pBound z) (qBound z)) (Nat.add_le_add (pBound z) (qBound z))
  have sub (z : A) : t z+d z=l*(p z+q z) := sub_add (penalty_le l (p z) (q z) (bound z))
  have eqSum : sum t xs + sum d xs = 2*l*B := by
    rw [sum_additive]
    have eq : sum (fun z => t z+d z) xs = sum (fun z => l*(p z+q z)) xs := by
      clear pSum qSum mem
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        change t a+d a + sum (fun z => t z+d z) xs = l*(p a+q a) + sum (fun z => l*(p z+q z)) xs
        -- prove this independently of normalized-row witnesses
        exact (congrArg (fun u => u + sum (fun z => t z+d z) xs) (sub a)).trans
          (congrArg (Nat.add (l*(p a+q a))) (ih))
    rw [eq, sum_linear, pSum, qSum, mul_assoc0, Nat.mul_comm 2 (l*B), Nat.mul_succ, Nat.mul_one, mul_add0]
  have pos : 0 < sum d xs := by
    have wd : 0 < d witness := Nat.mul_pos (distance_pos different) (distance_pos different)
    have d_le (ys : List A) (wm : witness ∈ ys) : d witness ≤ sum d ys := by
      induction ys with
      | nil => cases wm
      | cons a ys ih =>
        cases wm with
        | head => exact Nat.le_add_right _ _
        | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    exact Nat.lt_of_lt_of_le wd (d_le xs mem)
  exact ⟨fun z => discountedProbe_bound l (p z) (q z) (bound z), eqSum,
    eqSum ▸ Nat.lt_add_of_pos_right pos⟩

#print axioms sharpened_overlap
end Sharp
