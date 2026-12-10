import Edition.InteriorKL

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.MixedSmoothing
open Optimization
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

def blend (u : Nat) (q w : X → Nat) (i : X) := u*q i+w i

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem pc (a k n : Nat) : (a^k)^n = a^(k*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]
private theorem addTimes (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem mass (L : List X) (u : Nat) (q w : X → Nat) :
    sumMass L (blend u q w) = u*sumMass L q + sumMass L w := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change (u*q i+w i)+_ = u*(q i+_)+(w i+_)
    rw [ih,Nat.mul_add,Nat.add_assoc,←Nat.add_assoc (w i),Nat.add_comm (w i) (u*sumMass xs q),
      Nat.add_assoc,Nat.add_assoc]

theorem blend_weight (L : List X) (u : Nat) (q w t : X → Nat) :
    weightProduct L (blend u q w) t = (weightProduct L q t)^u * weightProduct L w t := by
  induction L with
  | nil => change 1=1^u*1; rw [Nat.one_pow]
  | cons i xs ih =>
    change t i^(u*q i+w i)*_ = (t i^(q i)*_)^u*(t i^(w i)*_)
    rw [ih,power_add,product_power,pc,Nat.mul_comm u (q i),shuffle]

private theorem mono (L : List X) (q v w : X → Nat) (h : ∀ i ∈ L, 0<q i → v i≤w i) :
    weightProduct L q v ≤ weightProduct L q w := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    apply Nat.mul_le_mul _ (ih (fun j hj => h j (.tail _ hj)))
    cases he : q i with
    | zero => exact Nat.le_refl _
    | succ n => exact Nat.pow_le_pow_left (h i (.head _) (he ▸ Nat.zero_lt_succ _)) _

private theorem numerator_bound (L : List X) (u : Nat) (q w : X → Nat) :
    (u^sumMass L q * weightProduct L q q)^u * weightProduct L w w ≤
      weightProduct L (blend u q w) (blend u q w) := by
  rw [blend_weight,←product_rescale]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (mono L q _ _ (fun _ _ _ => Nat.le_add_right _ _)) _)
    (mono L w _ _ (fun _ _ _ => Nat.le_add_left _ _))

private theorem floor_bound (L : List X) (u F : Nat) (q p w : X → Nat)
    (h : ∀ i ∈ L, 0<q i → w i≤F*p i) :
    weightProduct L q (blend u p w) ≤ (u+F)^sumMass L q * weightProduct L q p := by
  rw [←product_rescale]
  apply mono
  intro i hi pos
  rw [addTimes]
  exact Nat.add_le_add_left (h i hi pos) _

private theorem background_bound (L : List X) (u : Nat) (p w : X → Nat) (N : Nat)
    (hp : sumMass L p=N) (hw : sumMass L w=N) (pos : 0<N) :
    weightProduct L w (blend u p w) ≤ (u+1)^N*weightProduct L w w := by
  have hy : sumMass L (blend u p w)=(u+1)*N := by rw [mass,hp,hw,Nat.succ_mul]
  have g := RationalGibbs.cost_nonneg L w (blend u p w) (hw ▸ pos)
    (hy ▸ Nat.mul_pos (Nat.zero_lt_succ _) pos)
  change weightProduct L w (blend u p w)*(sumMass L w)^(sumMass L w) ≤
    weightProduct L w w*(sumMass L (blend u p w))^(sumMass L w) at g
  rw [hw,hy,product_power,←mul_assoc,Nat.mul_comm (weightProduct L w w)] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos pos)

/-- Homogeneous finite score before total factors. The weight of the reference
replacement may be arbitrary off the candidate support. -/
theorem flag_product (L : List X) (u F N E : Nat) (q p w : X → Nat)
    (hq : sumMass L q=N) (hp : sumMass L p=N) (hw : sumMass L w=N)
    (pos : 0<N) (up : 0<u) (floor : ∀ i ∈ L, 0<q i → w i ≤ F*p i)
    (loss : (u+F)^u*(u+1) ≤ u^u*2^E) :
    (weightProduct L q q)^u * weightProduct L (blend u q w) (blend u p w) ≤
      weightProduct L (blend u q w) (blend u q w) * (weightProduct L q p)^u * 2^(E*N) := by
  let Q := weightProduct L q q
  let P := weightProduct L q p
  let W := weightProduct L w w
  let A := weightProduct L (blend u q w) (blend u q w)
  have f := floor_bound L u F q p w floor
  rw [hq] at f
  have g := background_bound L u p w N hp hw pos
  have n := numerator_bound L u q w
  rw [hq] at n
  let c := (u^N)^u
  let Xden := weightProduct L (blend u q w) (blend u p w)
  have y : Xden ≤ (((u+F)^N*P)^u)*((u+1)^N*W) := by
    rw [show Xden=(weightProduct L q (blend u p w))^u * weightProduct L w (blend u p w) from
      blend_weight L u q w _]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left f u) g
  apply Nat.le_of_mul_le_mul_right (c:=c) _ (Nat.pow_pos (Nat.pow_pos up))
  change (Q^u*Xden)*c ≤ (A*P^u*2^(E*N))*c
  calc
    _ ≤ (Q^u*((((u+F)^N*P)^u)*((u+1)^N*W)))*c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y)
    _ = ((u^N*Q)^u*W) * P^u * ((u+F)^u*(u+1))^N := by
      dsimp only [c]
      conv => lhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
    _ ≤ A*P^u*(u^u*2^E)^N := Nat.mul_le_mul (Nat.mul_le_mul_right _ n) (Nat.pow_le_pow_left loss N)
    _ = _ := by
      dsimp only [c]
      conv => lhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [product_power,pc,mul_assoc,lc,Nat.mul_comm]

def weight (F k : Nat) := (2*F)*2^k
def allowance (F k : Nat) := (2*F)+(2*F+k)

theorem explicit_loss (F k : Nat) :
    let u := weight F k
    (u+F)^u*(u+1) ≤ u^u*2^(allowance F k) := by
  let K := 2^k
  let u := weight F k
  have identity : (2*K)*F=u := by
    unfold u weight K
    conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
  have near : (2*K)*(u+F) ≤ (2*K+1)*u := by
    rw [Nat.mul_add,identity,Nat.succ_mul (2*K) u]
    exact Nat.le_refl _
  have powbound : (u+F)^u ≤ 2^(2*F)*u^u := by
    have h := Nat.pow_le_pow_left (InteriorKL.near_ratio_power K _ _ near) (2*F)
    rw [product_power,pc,pc,Nat.mul_comm K (2*F)] at h
    exact h
  have kp : 0<K := Nat.pow_pos (by decide)
  have su : u+1 ≤ 2^(2*F+k) := calc
    u+1 ≤ u+K := Nat.add_le_add_left kp _
    _ = (2*F+1)*K := (Nat.succ_mul _ _).symm
    _ ≤ (2^(2*F))*K := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := (power_add 2 (2*F) k).symm
  calc
    _ ≤ (2^(2*F)*u^u)*2^(2*F+k) := Nat.mul_le_mul powbound su
    _ = _ := by rw [Nat.mul_comm (2^(2*F)),mul_assoc,←power_add]; rfl

/-- Direct inequality on the exponentiated codes used by the original evaluator,
with a known flag-dependent bit error E*N. -/
theorem score (L : List X) (F k N : Nat) (q p w : X → Nat)
    (hq : sumMass L q=N) (hp : sumMass L p=N) (hw : sumMass L w=N)
    (pos : 0<N) (fp : 0<F) (floor : ∀ i∈L, 0<q i → w i≤F*p i) :
    let u := weight F k
    let src := cost L q p
    let out := cost L (blend u q w) (blend u p w)
    src.numerator^u*out.denominator ≤ out.numerator*src.denominator^u*2^(allowance F k*N) := by
  let u := weight F k
  let x := blend u q w
  let y := blend u p w
  have up : 0<u := Nat.mul_pos (Nat.mul_pos (by decide) fp) (Nat.pow_pos (by decide))
  have eq : sumMass L x=sumMass L y := by change sumMass L (blend _ _ _)=sumMass L (blend _ _ _); rw [mass,mass,hq,hp]
  have b := flag_product L u F N (allowance F k) q p w hq hp hw pos up floor (explicit_loss F k)
  let common := (N^N)^u*(sumMass L y)^(sumMass L y)
  change (weightProduct L q q*(sumMass L p)^(sumMass L q))^u *
    (weightProduct L x y * (sumMass L x)^(sumMass L x)) ≤
    (weightProduct L x x*(sumMass L y)^(sumMass L x))*
    (weightProduct L q p*(sumMass L q)^(sumMass L q))^u * _
  rw [hq,hp,eq,product_power,product_power]
  calc
    _ = ((weightProduct L q q)^u*weightProduct L x y)*common := by
      unfold common
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
    _ ≤ (weightProduct L x x*(weightProduct L q p)^u*2^(allowance F k*N))*common := Nat.mul_le_mul_right _ b
    _ = _ := by
      unfold common
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]

private theorem al (a b c : Nat) : a+(b+c)=b+(a+c) := by
  rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]

private theorem powStrict {x y k : Nat} (h : x<y) (hk : 0<k) : x^k<y^k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ n =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt h) n))
      (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)))

private theorem cutStep (A B C D u E N m n : Nat)
    (up : 0<u) (dp : 0<D) (margin : m+n*E ≤ u)
    (lo : B^n*2^((m+1)*N)<A^n) (loss : A^u*D ≤ C*B^u*2^(E*N)) :
    D^n * 2^(m*((u+1)*N)) < C^n := by
  have exponent : m*((u+1)*N)+E*N*n ≤ (m+1)*N*u := calc
    _ = (m*u)*N+(m+n*E)*N := by
      conv => lhs; simp only [addTimes,Nat.mul_add,Nat.one_mul,Nat.mul_one,mul_assoc,lc,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [addTimes,Nat.mul_add,Nat.one_mul,Nat.mul_one,mul_assoc,lc,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
    _ ≤ (m*u)*N+u*N := Nat.add_le_add_left (Nat.mul_le_mul_right _ margin) _
    _ = _ := by
      conv => lhs; simp only [addTimes,Nat.mul_add,Nat.one_mul,Nat.mul_one,mul_assoc,lc,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
      all_goals conv => rhs; simp only [addTimes,Nat.mul_add,Nat.one_mul,Nat.mul_one,mul_assoc,lc,Nat.mul_comm,Nat.add_assoc,al,Nat.add_comm]
  apply Nat.lt_of_not_ge
  intro bad
  have bad' : A^(u*n)*D^n ≤ ((B^n*2^((m+1)*N))^u)*D^n := calc
    _ = (A^u*D)^n := by rw [product_power,pc]
    _ ≤ (C*B^u*2^(E*N))^n := Nat.pow_le_pow_left loss n
    _ = C^n*(B^(u*n)*2^(E*N*n)) := by rw [product_power,product_power,pc,pc,mul_assoc]
    _ ≤ (D^n*2^(m*((u+1)*N)))*(B^(u*n)*2^(E*N*n)) := Nat.mul_le_mul_right _ bad
    _ = (B^(u*n)*2^(m*((u+1)*N)+E*N*n))*D^n := by
      rw [power_add]
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
    _ ≤ (B^(u*n)*2^((m+1)*N*u))*D^n := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exponent))
    _ = _ := by rw [product_power,pc,pc,Nat.mul_comm n u]
  have strict := powStrict lo up
  rw [pc,Nat.mul_comm n u] at strict
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right bad' (Nat.pow_pos dp)) strict

theorem lower_reading (L : List X) (F k N m n : Nat) (q p w : X → Nat)
    (hq : sumMass L q=N) (hp : sumMass L p=N) (hw : sumMass L w=N)
    (pos : 0<N) (fp : 0<F) (floor : ∀ i∈L, 0<q i → w i≤F*p i)
    (full : ∀ i∈L, 0<w i) (margin : m+n*allowance F k ≤ weight F k)
    (finite : (cost L q p).finite)
    (lo : LogOrder.lowerCut (RationalKL.finiteValue L q p (hq ▸ pos) (hp ▸ pos) finite) (m+1) n) :
    let u := weight F k
    let x := blend u q w
    let y := blend u p w
    ∃ hx hy, ∃ a : RationalKL.BitValue, RationalKL.evaluate L x y hx hy = some a ∧ LogOrder.lowerCut a m n := by
  let u := weight F k
  let x := blend u q w
  let y := blend u p w
  have up : 0<u := Nat.mul_pos (Nat.mul_pos (by decide) fp) (Nat.pow_pos (by decide))
  have sums (a : X → Nat) (ha : sumMass L a=N) : sumMass L (blend u a w)=(u+1)*N := by
    rw [mass,ha,hw,Nat.succ_mul u N]
  have px : 0<sumMass L x := (sums q hq) ▸ Nat.mul_pos (Nat.zero_lt_succ _) pos
  have py : 0<sumMass L y := (sums p hp) ▸ Nat.mul_pos (Nat.zero_lt_succ _) pos
  have outF : (cost L x y).finite := (cost_finite_iff _ _ _ px).mpr (fun i hi _ =>
    Nat.lt_of_lt_of_le (full i hi) (Nat.le_add_left _ _))
  refine ⟨px,py,RationalKL.finiteValue L x y px py outF,dite_eq_left outF,?_⟩
  apply (LogOrder.bracket_cut_iff _ _ _ _ _).mpr
  have h := (LogOrder.bracket_cut_iff _ _ _ _ _).mp lo
  change (cost L q p).denominator^n*2^((m+1)*sumMass L q)<(cost L q p).numerator^n at h
  rw [hq] at h
  change (cost L x y).denominator^n*2^(m*sumMass L (blend u q w)) < (cost L x y).numerator^n
  rw [sums q hq]
  exact cutStep _ _ _ _ u (allowance F k) N m n up outF margin h (score L F k N q p w hq hp hw pos fp floor)

/-- A fixed cut slack determines a computable smoothing weight, independently
of the grid totals and of the individual stage. -/
def cutoff (F m n : Nat) : Nat :=
  let j := (m+n*(2*F+2*F))+2*n+1
  j+j

theorem enough (F m n : Nat) (fp : 0<F) : m+n*allowance F (cutoff F m n) ≤ weight F (cutoff F m n) := by
  let a := m+n*(2*F+2*F)
  let j := a+2*n+1
  have aj : a≤j := Nat.le_trans (Nat.le_add_right a _) (Nat.le_succ _)
  have nj : 2*n≤j := Nat.le_trans (Nat.le_add_left _ a) (Nat.le_succ _)
  have exp : m+n*allowance F (cutoff F m n) = a+(2*n)*j := by
    change m+n*(2*F+(2*F+(j+j))) = (m+n*(2*F+2*F))+(2*n)*j
    rw [←Nat.add_assoc (2*F) (2*F),Nat.mul_add]
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [Nat.mul_add n j j,Nat.two_mul n,addTimes]
  calc
    _ = _ := exp
    _ ≤ j+j*j := Nat.add_le_add aj (Nat.mul_le_mul_right j nj)
    _ ≤ (j+1)*(j+1) := by
      rw [Nat.succ_mul j (j+1),Nat.mul_succ]
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_add_right _ _)
    _ ≤ 2^j*2^j := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
    _ = 2^(j+j) := (power_add 2 j j).symm
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) fp)

end Edition.MixedSmoothing




#print axioms Edition.MixedSmoothing.flag_product
#print axioms Edition.MixedSmoothing.explicit_loss
#print axioms Edition.MixedSmoothing.score
#print axioms Edition.MixedSmoothing.lower_reading
#print axioms Edition.MixedSmoothing.enough
