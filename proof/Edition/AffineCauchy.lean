import Edition.InteriorKL
set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.AffineCauchy
open RealKLExtension (CloseFraction)
open Arithmetic (mul_assoc)

private theorem ml (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem al (a b c : Nat) : a+(b+c)=b+(a+c) := by rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]
private theorem rd (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem cancel_common {x y a o : Nat} (h : a+x+o ≤ a+y+o) : x ≤ y := by
  exact Nat.le_of_not_lt (fun opp => Nat.not_lt_of_ge h (Nat.add_lt_add_right (Nat.add_lt_add_left opp a) o))

private theorem scalar_step {a f c g x y o T i j : Nat}
    (up : a+x+o ≤ c+c+i) (down : g+g ≤ f+y+o+j)
    (bb : f ≤ a+T) (cc : c ≤ g+T) (ei : i ≤ T) (ej : j ≤ T) :
    x ≤ y+(T+T+T+T+T+T) := by
  apply cancel_common (a:=a) (o:=o)
  calc
    a+x+o ≤ c+c+i := up
    _ ≤ (g+T)+(g+T)+T := Nat.add_le_add (Nat.add_le_add cc cc) ei
    _ = (g+g)+(T+T+T) := by
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ f+y+o+j+(T+T+T) := Nat.add_le_add_right down _
    _ ≤ (a+T)+y+o+T+(T+T+T) := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right bb _) _) ej) _
    _ = a+(y+(T+T+T+T+T))+o := by
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ a+(y+(T+T+T+T+T+T))+o := Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ T) y) a) o

private theorem cancel_three {x y u v H : Nat}
    (h : x*(3*v)*(3*H) ≤ y*(3*u)*(3*H)+(3*u)*(3*v)) :
    x*v*H ≤ y*u*H+u*v := by
  apply Nat.le_of_mul_le_mul_right (c:=3*3) _ (by decide)
  calc
    x*v*H*(3*3) = x*(3*v)*(3*H) := by
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ _ := h
    _ = (y*u*H+u*v)*(3*3) := by
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]

private theorem direction {b c d f g e u v h : Nat}
    (p : b+d*3+2*u ≤ c*2+4) (q : g*2 ≤ f+e*3+2*v+2)
    (back : f*u*(2*h) ≤ b*v*(2*h)+u*v)
    (fore : c*v*(2*h) ≤ g*u*(2*h)+u*v)
    (hu : 4*(2*h) ≤ u) (hv : 4*(2*h) ≤ v) :
    d*v*h ≤ e*u*h+u*v := by
  let H := 2*h
  let T := u*v
  let O := 2*u*v*H
  have ei : (4*v)*H ≤ T := calc
    _ = (4*H)*v := by
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_right v hu
  have ej : (2*u)*H ≤ T := calc
    _ = u*(2*H) := by
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left u (Nat.le_trans (Nat.mul_le_mul_right H (by decide : 2≤4)) hv)
  have up : b*v*H+(d*3*v*H)+O ≤ (c*v*H)+(c*v*H)+(4*v)*H := calc
    _ = ((b+d*3+2*u)*v)*H := by
      dsimp only [O]
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ ((c*2+4)*v)*H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right v p)
    _ = _ := by
      rw [Nat.mul_succ c 1,Nat.mul_one]
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
  have down : (g*u*H)+(g*u*H) ≤ f*u*H+e*3*u*H+O+(2*u)*H := calc
    _ = (g*2*u)*H := by
      rw [Nat.mul_succ g 1,Nat.mul_one]
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ ((f+e*3+2*v+2)*u)*H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right u q)
    _ = _ := by
      dsimp only [O]
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
  have out := scalar_step up down back fore ei ej
  have t6 : T+T+T+T+T+T = T*(3*2) := by
    change _ = T*6
    rw [Nat.mul_succ T 5,Nat.mul_succ T 4,Nat.mul_succ T 3,Nat.mul_succ T 2,Nat.mul_succ T 1,Nat.mul_one]
  apply Nat.le_of_mul_le_mul_right (c:=3*2) _ (by decide)
  calc
    d*v*h*(3*2) = d*3*v*H := by
      dsimp only [H]
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ _ := out
    _ = (e*u*h+u*v)*(3*2) := by
      rw [t6]; dsimp only [H,T]
      conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,ml,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]

/-- Two Cauchy lifted readings and the integer digit errors force a Cauchy
reading before the lift. Denominator growth makes both additive errors vanish. -/
theorem cauchy (b c d u : Nat → Nat)
    (cb : ∀ h, ∃ T, ∀ i j, T ≤ i → T ≤ j → CloseFraction h (b i) (3*u i) (b j) (3*u j))
    (cc : ∀ h, ∃ T, ∀ i j, T ≤ i → T ≤ j → CloseFraction h (c i) (3*u i) (c j) (3*u j))
    (up : ∀ k, b k+d k*3+2*u k ≤ c k*2+4)
    (down : ∀ k, c k*2 ≤ b k+d k*3+2*u k+2)
    (growth : ∀ k, 2^k ≤ u k) :
    ∀ h, ∃ T, ∀ i j, T ≤ i → T ≤ j → CloseFraction h (d i) (u i) (d j) (u j) := by
  intro h
  obtain ⟨A,ha⟩ := cb (3*(2*h))
  obtain ⟨B,hb⟩ := cc (3*(2*h))
  let prec := 4*(2*h)
  let T := prec+A+B
  have floor (i : Nat) (hi : T≤i) : prec ≤ u i :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right prec A) (Nat.le_add_right _ B)) hi)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (growth i))
  have boundA : A ≤ T := Nat.le_trans (Nat.le_add_left A prec) (Nat.le_add_right _ B)
  have boundB : B ≤ T := Nat.le_add_left B (prec+A)
  refine ⟨T,?_⟩
  intro i j hi hj
  have left (i j : Nat) (hi : T≤i) (hj : T≤j) : d i*u j*h ≤ d j*u i*h+u i*u j := by
    have bp := (ha j i (Nat.le_trans boundA hj) (Nat.le_trans boundA hi)).1
    rw [Nat.mul_comm (3*u j) (3*u i)] at bp
    have cp := (hb i j (Nat.le_trans boundB hi) (Nat.le_trans boundB hj)).1
    have bc := cancel_three (x:=b j) (y:=b i) (u:=u j) (v:=u i) (H:=2*h)
    have bc' : b j*u i*(2*h) ≤ b i*u j*(2*h)+u i*u j := by
      rw [Nat.mul_comm (u i) (u j)]
      apply bc
      rw [Nat.mul_comm (3*u j) (3*u i)]
      exact bp
    exact direction (up i) (down j) bc' (cancel_three cp) (floor i hi) (floor j hj)
  exact ⟨left i j hi hj, (Nat.mul_comm (u j) (u i)) ▸ left j i hj hi⟩

private theorem flip {H a A b B} (p : CloseFraction H a A b B) : CloseFraction H b B a A :=
  ⟨Nat.mul_comm A B ▸ p.2, Nat.mul_comm A B ▸ p.1⟩

private theorem shrink {h b u f v} (p : CloseFraction (3*h) b (3*u) f (3*v)) :
    CloseFraction h b u f v :=
  ⟨cancel_three p.1,Nat.mul_comm v u ▸ cancel_three (flip p).1⟩

/-- Two separate mixed-face digit families that agree in both lifted
readings converge to the same real reading after recovery. -/
theorem agree (b c d u f g e v : Nat → Nat)
    (cb : ∀ h, ∃ T, ∀ k, T≤k → CloseFraction h (b k) (3*u k) (f k) (3*v k))
    (cc : ∀ h, ∃ T, ∀ k, T≤k → CloseFraction h (c k) (3*u k) (g k) (3*v k))
    (up : ∀ k, b k+d k*3+2*u k ≤ c k*2+4)
    (down : ∀ k, c k*2 ≤ b k+d k*3+2*u k+2)
    (up' : ∀ k, f k+e k*3+2*v k ≤ g k*2+4)
    (down' : ∀ k, g k*2 ≤ f k+e k*3+2*v k+2)
    (growth : ∀ k, 2^k ≤ u k) (growth' : ∀ k, 2^k ≤ v k) :
    ∀ h, ∃ T, ∀ k, T≤k → CloseFraction h (d k) (u k) (e k) (v k) := by
  intro h
  obtain ⟨A,ba⟩ := cb (3*(2*h))
  obtain ⟨B,ca⟩ := cc (3*(2*h))
  let L := 4*(2*h)
  refine ⟨L+A+B,?_⟩
  intro k kLarge
  have aa : A ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_add_left A L) (Nat.le_add_right _ B)) kLarge
  have bb : B ≤ k := Nat.le_trans (Nat.le_add_left B (L+A)) kLarge
  have floor : L ≤ 2^k := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right L A) (Nat.le_add_right _ B)) kLarge)
    (Nat.le_of_lt Nat.lt_two_pow_self)
  have hu := Nat.le_trans floor (growth k)
  have hv := Nat.le_trans floor (growth' k)
  have bq := shrink (ba k aa)
  have cq := shrink (ca k bb)
  exact ⟨direction (up k) (down' k) bq.2 cq.1 hu hv,
    Nat.mul_comm (v k) (u k) ▸ direction (up' k) (down k) (flip bq).2 (flip cq).1 hv hu⟩

end Edition.AffineCauchy
#print axioms Edition.AffineCauchy.cauchy

#print axioms Edition.AffineCauchy.agree
