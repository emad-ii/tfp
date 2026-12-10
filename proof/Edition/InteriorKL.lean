import Edition.LogOrder
import Edition.RealKLExtension

set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.InteriorKL
open Edition.Optimization
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

private theorem left_comm (a b c : Nat) : a*(b*c) = b*(a*c) :=
  (mul_assoc a b c).symm.trans ((congrArg (·*c) (Nat.mul_comm a b)).trans (mul_assoc b a c))

private theorem dist_right (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem pow_comp (a n k : Nat) : (a^n)^k = a^(n*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]



private theorem reverseBernoulli (a n j : Nat) (total : n+j = a+1) :
    j*(a+1)^n ≤ (a+1)*a^n := by
  induction n generalizing j with
  | zero =>
    rw [Nat.zero_add] at total
    exact total ▸ Nat.le_refl _
  | succ n ih =>
    have room : n+(j+1) = a+1 := (Nat.succ_add n j).symm.trans total
    have prior := Nat.le_add_left (j+1) n
    rw [room] at prior
    have bound : j ≤ a := Nat.le_of_succ_le_succ prior
    have step : j*(a+1) ≤ (j+1)*a := by
      rw [Nat.mul_succ, Nat.succ_mul]
      exact Nat.add_le_add_left bound _
    calc
      j*(a+1)^(n+1) = (j*(a+1))*(a+1)^n := by
        rw [Nat.pow_succ, Edition.Arithmetic.mul_assoc, Nat.mul_comm ((a+1)^n)]
      _ ≤ ((j+1)*a)*(a+1)^n := Nat.mul_le_mul_right _ step
      _ = ((j+1)*(a+1)^n)*a := by
        rw [Edition.Arithmetic.mul_assoc, Nat.mul_comm a ((a+1)^n), ← Edition.Arithmetic.mul_assoc]
      _ ≤ ((a+1)*a^n)*a := Nat.mul_le_mul_right _ (ih (j+1) room)
      _ = (a+1)*a^(n+1) := Edition.Arithmetic.mul_assoc _ _ _

/-- A relative change of at most one part in 2K costs at most a factor of two
under the K-th power. Both zero cases are included. -/
theorem near_ratio_power (K x y : Nat) (close : (2*K)*x ≤ (2*K+1)*y) :
    x^K ≤ 2*y^K := by
  have total : K+(K+1) = 2*K+1 := by rw [Nat.two_mul, Nat.add_assoc]
  have b := reverseBernoulli (2*K) K (K+1) total
  have twice : 2*K+1 ≤ 2*(K+1) := by
    rw [Nat.mul_succ]
    exact Nat.le_succ _
  have bound : (2*K+1)^K ≤ 2*(2*K)^K := by
    apply Nat.le_of_mul_le_mul_left (c := K+1) _ (Nat.zero_lt_succ _)
    calc
      (K+1)*(2*K+1)^K ≤ (2*K+1)*(2*K)^K := b
      _ ≤ (2*(K+1))*(2*K)^K := Nat.mul_le_mul_right _ twice
      _ = (K+1)*(2*(2*K)^K) := by rw [Nat.mul_comm 2 (K+1), Edition.Arithmetic.mul_assoc]
  have mayCancel : 0 < (2*K)^K := by
    cases K with
    | zero => exact Nat.zero_lt_one
    | succ k => exact Nat.pow_pos (Nat.mul_pos (by decide) (Nat.zero_lt_succ k))
  have h := Nat.pow_le_pow_left close K
  rw [Edition.Optimization.product_power (2*K) x K, Edition.Optimization.product_power (2*K+1) y K] at h
  apply Nat.le_of_mul_le_mul_left (c := (2*K)^K) _ mayCancel
  calc
    (2*K)^K*x^K ≤ (2*K+1)^K*y^K := h
    _ ≤ (2*(2*K)^K)*y^K := Nat.mul_le_mul_right _ bound
    _ = (2*K)^K*(2*y^K) := by rw [Nat.mul_comm 2 ((2*K)^K), Edition.Arithmetic.mul_assoc]


private theorem remainder {e f : Nat} (h : e ≤ f) : ∃ d, f=e+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨d+1,congrArg Nat.succ hd⟩

private theorem tail_power (x y e f F t : Nat) (ef : e ≤ f) (near : f ≤ e+t)
    (cap : x ≤ y*2^F) : y^e*x^f ≤ (x^e*y^f)*2^(F*t) := by
  obtain ⟨d,ed⟩ := remainder ef
  have dt : d ≤ t := Nat.le_of_not_lt fun opp =>
    Nat.not_lt_of_ge (ed ▸ near) (Nat.add_lt_add_left opp e)
  have h := Nat.pow_le_pow_left cap d
  rw [product_power,pow_comp] at h
  have h' := Nat.le_trans h (Nat.mul_le_mul_left (y^d)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left F dt)))
  rw [ed,power_add,power_add]
  calc
    y^e*(x^e*x^d) = (x^e*y^e)*x^d := by
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ (x^e*y^e)*(y^d*2^(F*t)) := Nat.mul_le_mul_left _ h'
    _ = (x^e*(y^e*y^d))*2^(F*t) := by
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]

/-- Integer cross products bound the extra copies of a likelihood ratio whose
multiplicity moves from e to f. Both signs of the change are included. -/
theorem weight_motion (r s e f F t : Nat) (ef : e ≤ f+t) (fe : f ≤ e+t)
    (rs : r ≤ s*2^F) (sr : s ≤ r*2^F) :
    r^e*s^f ≤ (s^e*r^f)*2^(F*t) := by
  cases Nat.le_total e f with
  | inl le => exact tail_power s r e f F t le fe sr
  | inr le =>
    rw [Nat.mul_comm (r^e) (s^f),Nat.mul_comm (s^e) (r^f)]
    exact tail_power r s f e F t le ef rs

theorem cell_change (q p r s e f F t K : Nat)
    (qr : (2*K)*q ≤ (2*K+1)*r) (sp : (2*K)*s ≤ (2*K+1)*p)
    (rs : r ≤ s*2^F) (sr : s ≤ r*2^F) (hr : 0<r) (hs : 0<s)
    (ef : e ≤ f+t) (fe : f ≤ e+t) :
    (q^e*s^f)^K ≤ (p^e*r^f)^K * 2^(2*e + (F*t)*K) := by
  have base : (q*s)^K ≤ (p*r)^K * 2^2 := calc
    (q*s)^K = q^K*s^K := product_power _ _ _
    _ ≤ (2*r^K)*(2*p^K) := Nat.mul_le_mul (near_ratio_power K q r qr) (near_ratio_power K s p sp)
    _ = (p*r)^K * 2^2 := by
      change _ = (p*r)^K*(2*2)
      rw [product_power]
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have moved := Nat.pow_le_pow_left (weight_motion r s e f F t ef fe rs sr) K
  have joined := Nat.mul_le_mul (Nat.pow_le_pow_left base e) moved
  let factor := (r^e*s^e)^K
  apply Nat.le_of_mul_le_mul_right (c := factor) _ (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos hs)))
  calc
    (q^e*s^f)^K*factor = ((q*s)^K)^e*(r^e*s^f)^K := by
      unfold factor
      conv => lhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ ((p*r)^K*2^2)^e*((s^e*r^f)*2^(F*t))^K := joined
    _ = ((p^e*r^f)^K*2^(2*e+(F*t)*K))*factor := by
      unfold factor
      conv => lhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]

private theorem add_left_comm (a b c : Nat) : a+(b+c) = b+(a+c) :=
  (Nat.add_assoc a b c).symm.trans ((congrArg (·+c) (Nat.add_comm a b)).trans (Nat.add_assoc b a c))

theorem product_change (xs : List X) (q p r s : X → Nat) (K F t : Nat)
    (cell : ∀ i, i ∈ xs → (q i^(q i)*s i^(r i))^K ≤
      (p i^(q i)*r i^(r i))^K*2^(2*q i+(F*t)*K)) :
    (weightProduct xs q q * weightProduct xs r s)^K ≤
    (weightProduct xs q p * weightProduct xs r r)^K * 2^(2*sumMass xs q+((F*t)*K)*xs.length) := by
  induction xs with
  | nil =>
    change 1^K ≤ 1^K * 1
    rw [Nat.mul_one]
    exact Nat.le_refl _
  | cons i xs ih =>
    have joined := Nat.mul_le_mul (cell i (.head _)) (ih (fun j hj => cell j (.tail _ hj)))
    let a := weightProduct xs q q
    let b := weightProduct xs q p
    let c := weightProduct xs r r
    let d := weightProduct xs r s
    let E := 2*sumMass xs q+((F*t)*K)*xs.length
    have exponent : (2*q i+(F*t)*K)+E = 2*(q i+sumMass xs q)+((F*t)*K)*(xs.length+1) := by
      unfold E
      rw [Nat.mul_add,Nat.mul_succ]
      conv => lhs; simp only [Nat.add_assoc,add_left_comm,Nat.add_comm]
      all_goals conv => rhs; simp only [Nat.add_assoc,add_left_comm,Nat.add_comm]
    calc
      ((q i^(q i)*a)*(s i^(r i)*d))^K = (q i^(q i)*s i^(r i))^K*(a*d)^K := by
        rw [shuffle,product_power]
      _ ≤ ((p i^(q i)*r i^(r i))^K*2^(2*q i+(F*t)*K))*((b*c)^K*2^E) := joined
      _ = ((p i^(q i)*b)*(r i^(r i)*c))^K*2^(2*(q i+sumMass xs q)+((F*t)*K)*(xs.length+1)) := by
        rw [←exponent,power_add]
        conv => lhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]


private theorem count_le_total (xs : List X) (q : X → Nat) (i : X) (hi : i ∈ xs) :
    q i ≤ sumMass xs q := by
  induction hi with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

def mesh (degree floorBound atoms : Nat) : Nat := floorBound * degree * (2+atoms)

/-- All four normalized histograms have the same grid total N. A count error
of t at each atom gives an upper error of 3/K bits when the resolution
satisfies F K (2+length) t ≤ N. -/
theorem grid_bound (xs : List X) (q p r s : X → Nat) (N K F t : Nat)
    (hq : sumMass xs q = N) (hp : sumMass xs p = N)
    (hr : sumMass xs r = N) (hs : sumMass xs s = N) (pos : 0<N) (floorPos : 0<F)
    (floor : ∀ i, i ∈ xs → N ≤ F*p i ∧ N ≤ F*r i ∧ N ≤ F*s i)
    (motion : ∀ i, i ∈ xs → q i ≤ r i+t ∧ r i ≤ q i+t ∧ s i ≤ p i+t)
    (precision : mesh K F xs.length*t ≤ N) :
    ((cost xs q p).numerator*(cost xs r s).denominator)^K ≤
      ((cost xs q p).denominator*(cost xs r s).numerator)^K*2^(3*N) := by
  have small : F*((2*K)*t) ≤ N := by
    have h := Nat.mul_le_mul_right t
      (Nat.mul_le_mul_left (F*K) (Nat.le_add_right 2 xs.length))
    apply Nat.le_trans _ precision
    change _ ≤ (F*K*(2+xs.length))*t
    calc
      F*((2*K)*t) = (F*K*2)*t := by
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      _ ≤ _ := h
  have budget : F*t*K*xs.length ≤ N := by
    have h := Nat.mul_le_mul_right t
      (Nat.mul_le_mul_left (F*K) (Nat.le_add_left xs.length 2))
    apply Nat.le_trans _ precision
    change _ ≤ (F*K*(2+xs.length))*t
    calc
      F*t*K*xs.length = (F*K*xs.length)*t := by
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      _ ≤ _ := h
  have relative {a b : Nat} (close : a ≤ b+t) (positive : N ≤ F*b) :
      (2*K)*a ≤ (2*K+1)*b := by
    have e := Nat.le_of_mul_le_mul_left (Nat.le_trans small positive) floorPos
    rw [Nat.succ_mul (2*K) b]
    exact Nat.le_trans (Nat.mul_le_mul_left (2*K) close)
      ((Nat.mul_add (2*K) b t).symm ▸ Nat.add_le_add_left e ((2*K)*b))
  have bounded {a : Nat} (h : N ≤ F*a) : N ≤ a*2^F :=
    Nat.le_trans h ((Nat.mul_comm a (2^F)).symm ▸
      Nat.mul_le_mul_right a (Nat.le_of_lt Nat.lt_two_pow_self))
  have active {a : Nat} (h : N ≤ F*a) : 0<a := by
    cases a with
    | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le pos h)).elim
    | succ a => exact Nat.zero_lt_succ _
  have cells i (hi : i ∈ xs) := cell_change (q i) (p i) (r i) (s i) (q i) (r i) F t K
    (relative (motion i hi).1 (floor i hi).2.1)
    (relative (motion i hi).2.2 (floor i hi).1)
    (Nat.le_trans (hr ▸ count_le_total xs r i hi) (bounded (floor i hi).2.2))
    (Nat.le_trans (hs ▸ count_le_total xs s i hi) (bounded (floor i hi).2.1))
    (active (floor i hi).2.1) (active (floor i hi).2.2) (motion i hi).1 (motion i hi).2.1
  have core := product_change xs q p r s K F t cells
  have exponent : 2*sumMass xs q + F*t*K*xs.length ≤ 3*N := by
    rw [hq, Nat.succ_mul 2 N]
    exact Nat.add_le_add_left budget _
  have reduced := Nat.le_trans core (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<2) exponent))
  unfold cost
  dsimp only
  rw [hq,hp,hr,hs]
  let c := ((N^N)*(N^N))^K
  calc
    ((weightProduct xs q q*N^N)*(weightProduct xs r s*N^N))^K =
        (weightProduct xs q q*weightProduct xs r s)^K*c := by rw [shuffle,product_power]
    _ ≤ ((weightProduct xs q p*weightProduct xs r r)^K*2^(3*N))*c := Nat.mul_le_mul_right c reduced
    _ = ((weightProduct xs q p*N^N)*(weightProduct xs r r*N^N))^K*2^(3*N) := by
      unfold c
      conv => lhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [product_power,pow_comp,power_add,mul_assoc,left_comm,Nat.mul_comm]

private theorem swap (a b c : Nat) : a*b*c = a*c*b := by
  rw [mul_assoc,Nat.mul_comm b c,←mul_assoc]

open Edition.PointScore
/-- Transfer all strict threshold tests under a cost bound in bits. -/
theorem shift (a b : Mass) (N K E : Nat) (pos : 0<N) 
    (hi : (a.den*b.num)^K ≤ (a.num*b.den)^K * 2^(E*N)) (m n : Nat) :
    LogOrder.lowerCut ⟨N,pos,LogReal.minusLogTwo a⟩ (m*K+E*n) (n*K) →
      LogOrder.lowerCut ⟨N,pos,LogReal.minusLogTwo b⟩ m n := by
  intro h
  have hit := (LogOrder.bracket_cut_iff a N pos _ _).mp h
  apply (LogOrder.bracket_cut_iff b N pos m n).mpr
  let y := (b.pow K).mul (Mass.half.pow (E*N))
  have cmp : (a.pow K).den*y.num ≤ y.den*(a.pow K).num := by
    change (a.pow K).den*((b.pow K).num*(Mass.half.pow _).num) ≤
      ((b.pow K).den*(Mass.half.pow _).den)*(a.pow K).num
    rw [(power_components a K).1,(power_components a K).2,(power_components b K).1,
      (power_components b K).2,(power_components Mass.half _).1,(power_components Mass.half _).2]
    change a.den^K*(b.num^K*1^(E*N)) ≤ (b.den^K*2^(E*N))*a.num^K
    rw [Nat.one_pow,Nat.mul_one,Nat.mul_comm (b.den^K*2^(E*N)),← mul_assoc]
    rw [product_power a.den b.num,product_power a.num b.den] at hi
    exact hi
  have hitpow : LogOrder.cut (a.pow K) ((m*K+E*n)*N) n := by
    unfold LogOrder.cut at hit ⊢
    rw [(power_components a K).1,(power_components a K).2,pow_comp,pow_comp,Nat.mul_comm K n]
    exact hit
  have moved := LogOrder.cut_mono _ _ cmp _ _ hitpow
  unfold LogOrder.cut at moved ⊢
  change ((b.pow K).num*(Mass.half.pow _).num)^n * 2^((m*K+E*n)*N) <
    ((b.pow K).den*(Mass.half.pow _).den)^n at moved
  rw [(power_components b K).1,(power_components b K).2,(power_components Mass.half _).1,
    (power_components Mass.half _).2] at moved
  change (b.num^K*1^(E*N))^n * 2^((m*K+E*n)*N) < (b.den^K*2^(E*N))^n at moved
  rw [Nat.one_pow,Nat.mul_one,product_power (b.den^K),pow_comp,pow_comp,
    pow_comp, Nat.mul_comm K n] at moved
  rw [dist_right, swap m K N, swap E n N,power_add,← mul_assoc] at moved
  apply Nat.lt_of_not_ge
  intro bad
  have order := Nat.pow_le_pow_left bad K
  rw [product_power,pow_comp,pow_comp,pow_comp] at order
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_right _ order) moved

private def strict (a : Ratio) (M m n : Nat) := a.denominator^n * 2^(m*M) < a.numerator^n

private theorem read_strict {X : Type u} (xs : List X) (q p : X → Nat)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite) (m n : Nat) :
    LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp hf) m n ↔ strict (cost xs q p) (sumMass xs q) m n :=
  LogOrder.bracket_cut_iff _ _ _ _ _

private theorem inflate (a : Ratio) (k M m n : Nat) (hk : 0<k) :
    strict (a.inflate k) M m n ↔ strict a M m n := by
  unfold strict
  change (k*a.denominator)^n * _ < (k*a.numerator)^n ↔ _
  rw [product_power k a.denominator,product_power k a.numerator,mul_assoc]
  exact ⟨fun h => Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_left _ bad) h,
    fun h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hk)⟩

private theorem power (a : Ratio) (k M m n : Nat) (hk : 0<k) :
    strict (a.power k) (k*M) m n ↔ strict a M m n := by
  unfold strict
  change (a.denominator^k)^n * 2^(m*(k*M)) < (a.numerator^k)^n ↔ _
  rw [pow_comp a.denominator,pow_comp a.numerator, Nat.mul_comm k n,
    ← pow_comp a.denominator, ← pow_comp a.numerator, Nat.mul_comm k M, ← mul_assoc,
    ← pow_comp 2, ← product_power]
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun b => Nat.not_lt_of_ge (Nat.pow_le_pow_left b k) h
  · intro h
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ j =>
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt h) j))
        (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)))

theorem rescaled_cut {X : Type u} (xs : List X) (q p : X → Nat) (c d : Nat) (hc : 0<c) (hd : 0<d)
    (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p) (hf : (cost xs q p).finite)
    (hq' : 0 < sumMass xs (fun i => c*q i)) (hp' : 0 < sumMass xs (fun i => d*p i))
    (hf' : (cost xs (fun i => c*q i) (fun i => d*p i)).finite) (m n : Nat) :
    LogOrder.lowerCut (RationalKL.finiteValue xs (fun i => c*q i) (fun i => d*p i) hq' hp' hf') m n ↔
    LogOrder.lowerCut (RationalKL.finiteValue xs q p hq hp hf) m n := by
  apply (read_strict _ _ _ _ _ _ _ _).trans
  apply Iff.trans _ (read_strict _ _ _ _ _ _ _ _).symm
  let qc := fun i => c*q i
  have eqRatio : cost xs qc (fun i => d*p i) = (cost xs qc p).inflate (d^sumMass xs qc) := by
    have e := reference_rescale_coordinates xs qc p d
    cases hs : cost xs qc (fun i => d*p i) with
    | mk a b =>
      rw [hs] at e
      exact (congrArg (fun x => Ratio.mk x b) e.1).trans (congrArg (Ratio.mk _) e.2)
  change strict (cost xs qc (fun i => d*p i)) (sumMass xs qc) m n ↔ _
  rw [eqRatio]
  apply (inflate _ _ _ _ _ (Nat.pow_pos hd)).trans
  change strict (cost xs (fun i => c*q i) p) (sumMass xs (fun i => c*q i)) m n ↔ _
  rw [candidate_rescale_coordinates, mass_rescale]
  exact (inflate _ _ _ _ _ (Nat.pow_pos (Nat.pow_pos hc))).trans (power _ _ _ _ _ hc)


open Edition.RealKLExtension (CloseFraction CloseLaw LawName Represents)

/-- Normalized finite rational readout; the three witnesses characterize exactly
the nonzero totals and finite support on which this value is defined. -/
abbrev bits (xs : List X) (q p : X → Nat) (hq : 0<sumMass xs q) (hp : 0<sumMass xs p)
    (hf : (cost xs q p).finite) := RationalKL.finiteValue xs q p hq hp hf

private theorem tick (H N : Nat) (hH : 0 < H) : ∃ t, H*t ≤ N ∧ N < H*(t+1) := by
  induction N with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [Nat.mul_one]
    exact hH
  | succ N ih =>
    obtain ⟨t,lower,upper⟩ := ih
    cases Nat.lt_or_ge (N+1) (H*(t+1)) with
    | inl room => exact ⟨t,Nat.le_trans lower (Nat.le_succ _),room⟩
    | inr edge =>
      have e : N+1 = H*(t+1) := Nat.le_antisymm upper edge
      refine ⟨t+1,edge,?_⟩
      rw [Nat.mul_succ H (t+1),e]
      exact Nat.lt_add_of_pos_right hH

private theorem round_move {H a b N t : Nat} (gap : N < H*(t+1))
    (le : H*a ≤ H*b+N) : a ≤ b+t := by
  apply Nat.le_of_not_lt
  intro bad
  have enough := Nat.le_trans (Nat.mul_le_mul_left H bad) le
  have large := Nat.add_lt_add_left gap (H*b)
  rw [←Nat.mul_add] at large
  exact Nat.not_lt_of_ge enough large

private theorem scale_move {H a b A B : Nat} (z : Nat)
    (bound : a*B*H ≤ b*A*H + A*B) :
    H*((B*z)*a) ≤ H*((A*z)*b)+(A*B)*z := by
  have tmp := Nat.mul_le_mul_right z bound
  rw [dist_right] at tmp
  have l : H*((B*z)*a) = a*B*H*z := by
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have r : H*((A*z)*b) = b*A*H*z := by
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  rw [l,r]
  exact tmp

private theorem scaled_floor {N c a A F : Nat} (eq : c*A = N) (h : A ≤ F*a) :
    N ≤ F*(c*a) := by
  rw [←eq]
  have e : F*(c*a) = c*(F*a) := by
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  rw [e]
  exact Nat.mul_le_mul_left c h

private theorem positive_scaled {q p : X → Nat} (xs : List X) {c d : Nat} (hc : 0<c) (hd : 0<d)
    (hq : 0<sumMass xs q) (hf : (cost xs q p).finite) :
    (cost xs (fun i=>c*q i) (fun i=>d*p i)).finite := by
  have hs := (cost_finite_iff xs q p hq).mp hf
  have pos : 0 < sumMass xs (fun i=>c*q i) := by
    rw [mass_rescale]
    exact Nat.mul_pos hc hq
  apply (cost_finite_iff _ _ _ pos).mpr
  intro i hi h
  have qi : 0<q i := by
    cases he : q i with
    | zero => exact (Nat.not_lt_zero _ ((he ▸ h) : 0<c*0)).elim
    | succ v => exact Nat.zero_lt_succ v
  exact Nat.mul_pos hd (hs i hi qi)

def Floors (xs : List X) (F : Nat) (a : X → Nat) : Prop :=
  ∀ i, i ∈ xs → sumMass xs a ≤ F*a i

def Near (xs : List X) (h : Nat) (a b : X → Nat) : Prop :=
  ∀ i, i ∈ xs → CloseFraction h (a i) (sumMass xs a) (b i) (sumMass xs b)

def Shifts (K E : Nat) (a b : RationalKL.BitValue) : Prop :=
  ∀ m n, LogOrder.lowerCut a (m*K+E*n) (n*K) → LogOrder.lowerCut b m n

/-- A common-grid reduction with independent totals for all four histograms. -/
theorem interior_modulus (xs : List X) (q p r s : X → Nat)
    (hq : 0<sumMass xs q) (hp : 0<sumMass xs p) (hr : 0<sumMass xs r) (hs : 0<sumMass xs s)
    (fqp : (cost xs q p).finite) (frs : (cost xs r s).finite)
    (K F : Nat) (kpos : 0<K) (fpos : 0<F)
    (fp : Floors xs F p) (fr : Floors xs F r) (fs : Floors xs F s)
    (qr : Near xs (mesh K F xs.length) q r) (ps : Near xs (mesh K F xs.length) p s) :
    Shifts K 3 (bits xs q p hq hp fqp) (bits xs r s hr hs frs) := by
  let A := sumMass xs q
  let B := sumMass xs r
  let C := sumMass xs p
  let D := sumMass xs s
  let N := (A*B)*(C*D)
  let cq := B*(C*D)
  let cr := A*(C*D)
  let cp := D*(A*B)
  let cs := C*(A*B)
  let H := mesh K F xs.length
  have npos : 0<N := Nat.mul_pos (Nat.mul_pos hq hr) (Nat.mul_pos hp hs)
  have u : cq*A = N := by
    unfold cq N
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have v : cr*B = N := by
    unfold cr N
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have w : cp*C = N := by
    unfold cp N
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have z : cs*D = N := by
    unfold cs N
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have cqp : 0<cq := Nat.mul_pos hr (Nat.mul_pos hp hs)
  have crp : 0<cr := Nat.mul_pos hq (Nat.mul_pos hp hs)
  have cpp : 0<cp := Nat.mul_pos hs (Nat.mul_pos hq hr)
  have csp : 0<cs := Nat.mul_pos hp (Nat.mul_pos hq hr)
  let Q := fun i => cq*q i
  let R := fun i => cr*r i
  let P := fun i => cp*p i
  let S := fun i => cs*s i
  have QN : sumMass xs Q = N := (mass_rescale _ _ _).trans u
  have RN : sumMass xs R = N := (mass_rescale _ _ _).trans v
  have PN : sumMass xs P = N := (mass_rescale _ _ _).trans w
  have SN : sumMass xs S = N := (mass_rescale _ _ _).trans z
  have fQP : (cost xs Q P).finite := positive_scaled xs cqp cpp hq fqp
  have fRS : (cost xs R S).finite := positive_scaled xs crp csp hr frs
  have hH : 0<H := Nat.mul_pos (Nat.mul_pos fpos kpos)
    (Nat.lt_of_lt_of_le (by decide : 0<2) (Nat.le_add_right 2 xs.length))
  obtain ⟨t,precision,room⟩ := tick H N hH
  have bounds i (hi : i ∈ xs) : Q i ≤ R i+t ∧ R i ≤ Q i+t ∧ S i ≤ P i+t := by
    have e := qr i hi
    have d := ps i hi
    have e₂ : (r i*A)*H ≤ (q i*B)*H + B*A := (Nat.mul_comm A B) ▸ e.2
    have d₂ : (s i*C)*H ≤ (p i*D)*H + D*C := (Nat.mul_comm C D) ▸ d.2
    have c₁ := scale_move (C*D) e.1
    have c₂ := scale_move (C*D) e₂
    have c₃ := scale_move (A*B) d₂
    rw [Nat.mul_comm B A] at c₂
    have eN : (D*C)*(A*B)=N := by
      unfold N
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    exact ⟨round_move room c₁,round_move room c₂,round_move room (eN ▸ c₃)⟩
  have code := grid_bound xs Q P R S N K F t QN PN RN SN npos fpos
    (fun i hi => ⟨scaled_floor w (fp i hi),scaled_floor v (fr i hi),scaled_floor z (fs i hi)⟩)
    bounds precision
  have Qpos := QN.symm ▸ npos
  have Ppos := PN.symm ▸ npos
  have Rpos := RN.symm ▸ npos
  have Spos := SN.symm ▸ npos
  intro m n h
  have h' := (rescaled_cut xs q p cq cp cqp cpp hq hp fqp Qpos Ppos fQP _ _).mpr h
  let a := RationalKL.reciprocal xs Q P Qpos Ppos fQP
  let b := RationalKL.reciprocal xs R S Rpos Spos fRS
  have fromQ : LogOrder.lowerCut ⟨N,npos,LogReal.minusLogTwo a⟩ (m*K+3*n) (n*K) := by
    apply (LogOrder.bracket_cut_iff _ _ _ _ _).mpr
    have c := (LogOrder.bracket_cut_iff a _ Qpos _ _).mp h'
    rwa [QN] at c
  have toR := shift a b N K 3 npos code m n fromQ
  apply (rescaled_cut xs r s cr cs crp csp hr hs frs Rpos Spos fRS _ _).mp
  apply (LogOrder.bracket_cut_iff b _ Rpos m n).mpr
  rw [RN]
  exact (LogOrder.bracket_cut_iff b N npos m n).mp toR


section Atoms
variable [DecidableEq X]
open Edition.RealKLExtension (eventMass)
private theorem absent (xs : List X) (q : X → Nat) (i : X) (none : i ∉ xs) :
    eventMass xs (fun a => decide (a=i)) q = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ i := fun e => none (e ▸ List.Mem.head _)
    have rest := ih (fun h => none (List.Mem.tail _ h))
    change (if decide (x=i) = true then q x else 0) + eventMass xs _ q = 0
    rw [decide_eq_false ne,rest]
    rfl

theorem singleton_event (xs : List X) (q : X → Nat) (i : X) (distinct : xs.Nodup) (member : i ∈ xs) :
    eventMass xs (fun a => decide (a=i)) q = q i := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    cases distinct with
    | cons different tail =>
      cases member with
      | head =>
        change (if decide (i=i) = true then q i else 0) + eventMass xs _ q = q i
        rw [decide_eq_true rfl, absent xs q i (fun hi => different i hi rfl)]
        exact Nat.add_zero _
      | tail _ hi =>
        have ne := different i hi
        change (if decide (x=i) = true then q x else 0) + eventMass xs _ q = q i
        rw [decide_eq_false ne, ih tail hi]
        exact Nat.zero_add _

theorem coordinate_close (xs : List X) (q r : X → Nat) (j : Nat) (i : X) (distinct : xs.Nodup)
    (member : i ∈ xs) (close : CloseLaw xs j q r) :
    CloseFraction j (q i) (sumMass xs q) (r i) (sumMass xs r) := by
  have h := close (fun x => decide (x=i))
  rw [singleton_event xs q i distinct member, singleton_event xs r i distinct member] at h
  exact h

end Atoms

/-- A rational presentation of a nonnegative real. Equality below is
observational equivalence of the normalized rational approximants. -/
structure RealName where
  num : Nat → Nat
  den : Nat → Nat
  positive : ∀ k, 0 < den k
  cauchy : ∀ h, ∃ T, ∀ i j, T ≤ i → T ≤ j → CloseFraction h (num i) (den i) (num j) (den j)

def SameReal (a b : RealName) : Prop := ∀ h, ∃ T, ∀ k, T ≤ k →
  CloseFraction h (a.num k) (a.den k) (b.num k) (b.den k)

def upperNum (a : RationalKL.BitValue) (k : Nat) := a.stream.numerator k
def upperDen (a : RationalKL.BitValue) (k : Nat) := a.divisor*2^k

private theorem excludes_upper (x : Mass) (f : Nat) (hf : 0<f) (k : Nat) :
    let b : RationalKL.BitValue := ⟨f,hf,LogReal.minusLogTwo x⟩
    ¬ LogOrder.lowerCut b (upperNum b k) (upperDen b k) := by
  intro b hit
  have h := (LogOrder.bracket_cut_iff x f hf _ _).mp hit
  let T := 2^k
  let A := LogBracket.upper x T
  change x.num^(f*T) * 2^(A*f) < x.den^(f*T) at h
  have bound := Nat.pow_le_pow_left (LogBracket.upper_spec x T).1 f
  rw [product_power,pow_comp,pow_comp,pow_comp,Nat.mul_comm T f] at bound
  exact Nat.not_lt_of_ge bound h

private theorem sum_eq {a b c d : Nat} (h : a=b) (k : c=d) : a+c=b+d :=
  (congrArg (·+c) h).trans (congrArg (b+·) k)

/-- Convert shifted cut comparisons into distances of actual upper digit
fractions. The two error budgets are the input score shift and digit width. -/
private theorem upper_motion (a b : RationalKL.BitValue) (i j h : Nat)
    (space : h*2 ≤ upperDen a i)
    (shifted : Shifts (2*(3*(h+1))) 3 a b)
    (closed : ¬ LogOrder.lowerCut b (upperNum b j) (upperDen b j)) :
    upperNum a i*upperDen b j*h ≤ upperNum b j*upperDen a i*h + upperDen a i*upperDen b j := by
  let A := upperNum a i
  let B := upperNum b j
  let U := upperDen a i
  let V := upperDen b j
  let H := 3*(h+1)
  let K := 2*H
  have no : ¬ LogOrder.lowerCut a (B*K+3*V) (V*K) := fun hit => closed (shifted B V hit)
  have quote : (V*K)*A ≤ ((B*K+3*V)*a.divisor)*2^i+V*K :=
    Nat.le_of_not_lt fun beyond => no ⟨i,beyond⟩
  have q : (A*V)*K ≤ ((B*U)*K + (U*V)*3) + V*K := by
    calc
      (A*V)*K = (V*K)*A := by
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      _ ≤ _ := quote
      _ = ((B*U)*K + (U*V)*3) + V*K := by
        unfold U upperDen
        rw [dist_right,dist_right]
        apply congrArg (·+V*K)
        apply sum_eq
        ·
          conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
          all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        ·
          conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
          all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have first : (U*V)*3*h ≤ (U*V)*H := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.le_succ h))
  have second : (V*K)*h ≤ (U*V)*H := calc
    (V*K)*h = (V*H)*(h*2) := by
      unfold K
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ (V*H)*U := Nat.mul_le_mul_left _ space
    _ = (U*V)*H := by
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have twice := Nat.add_le_add first second
  rw [←Nat.mul_add, ←Nat.two_mul H] at twice
  have order := Nat.mul_le_mul_right h q
  rw [dist_right,dist_right,Nat.add_assoc] at order
  have endbound := Nat.le_trans order (Nat.add_le_add_left twice ((B*U)*K*h))
  have kpos : 0 < K := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.zero_lt_succ _))
  apply Nat.le_of_mul_le_mul_right (c := K) _ kpos
  change (A*V*h)*K ≤ ((B*U)*h+U*V)*K
  rw [dist_right]
  calc
    (A*V*h)*K = A*V*K*h := swap _ _ _
    _ ≤ _ := endbound
    _ = B*U*h*K+U*V*K := congrArg (·+U*V*K) (swap _ _ _)

private theorem fine_digit (a : RationalKL.BitValue) {h i : Nat} (fine : h*2 ≤ i) :
    h*2 ≤ upperDen a i := Nat.le_trans fine (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_mul_of_pos_left _ a.divisor_pos))

private theorem digits_close (a b : RationalKL.BitValue) (i j h : Nat)
    (hi : h*2 ≤ i) (hj : h*2 ≤ j)
    (ab : Shifts (2*(3*(h+1))) 3 a b) (ba : Shifts (2*(3*(h+1))) 3 b a)
    (ca : ¬ LogOrder.lowerCut a (upperNum a i) (upperDen a i))
    (cb : ¬ LogOrder.lowerCut b (upperNum b j) (upperDen b j)) :
    CloseFraction h (upperNum a i) (upperDen a i) (upperNum b j) (upperDen b j) :=
  ⟨upper_motion a b i j h (fine_digit _ hi) ab cb,
    (Nat.mul_comm (upperDen b j) (upperDen a i)) ▸ upper_motion b a j i h (fine_digit _ hj) ba ca⟩


private theorem floor_mono (xs : List X) {q : X → Nat} {a b : Nat}
    (h : Floors xs a q) (ab : a ≤ b) : Floors xs b q :=
  fun i hi => Nat.le_trans (h i hi) (Nat.mul_le_mul_right _ ab)

private theorem floor_finite (xs : List X) (q p : X → Nat) (hq : 0<sumMass xs q)
    (hp : 0<sumMass xs p) (F : Nat) (floor : Floors xs F p) : (cost xs q p).finite := by
  apply (cost_finite_iff _ _ _ hq).mpr
  intro i hi _
  cases e : p i with
  | zero => exact (Nat.not_lt_zero _ (e ▸ Nat.lt_of_lt_of_le hp (floor i hi))).elim
  | succ k => exact Nat.zero_lt_succ _

private theorem negative_direction (xs : List X) (h : Nat) (a b : X → Nat)
    (near : Near xs h a b) : Near xs h b a := fun i hi =>
  ⟨(Nat.mul_comm (sumMass xs a) (sumMass xs b)) ▸ (near i hi).2,
   (Nat.mul_comm (sumMass xs a) (sumMass xs b)) ▸ (near i hi).1⟩

private theorem both_directions (xs : List X) (q p r s : X → Nat)
    (hq : 0<sumMass xs q) (hp : 0<sumMass xs p) (hr : 0<sumMass xs r) (hs : 0<sumMass xs s)
    (fqp : (cost xs q p).finite) (frs : (cost xs r s).finite)
    (K F : Nat) (kpos : 0<K) (fpos : 0<F)
    (fq : Floors xs F q) (fp : Floors xs F p) (fr : Floors xs F r) (fs : Floors xs F s)
    (qr : Near xs (mesh K F xs.length) q r) (ps : Near xs (mesh K F xs.length) p s) :
    Shifts K 3 (bits xs q p hq hp fqp) (bits xs r s hr hs frs) ∧
    Shifts K 3 (bits xs r s hr hs frs) (bits xs q p hq hp fqp) :=
  ⟨interior_modulus xs q p r s hq hp hr hs fqp frs K F kpos fpos fp fr fs qr ps,
    interior_modulus xs r s q p hr hs hq hp frs fqp K F kpos fpos fs fq fp
      (negative_direction _ _ _ _ qr) (negative_direction _ _ _ _ ps)⟩

structure InteriorPair (xs : List X) where
  finalLaw : LawName xs
  reference : LawName xs
  floorBound : Nat
  floor_pos : 0 < floorBound
  final_floor : ∀ k, Floors xs floorBound (finalLaw.counts k)
  reference_floor : ∀ k, Floors xs floorBound (reference.counts k)

def stage {xs : List X} (z : InteriorPair xs) (k : Nat) : RationalKL.BitValue :=
  bits xs (z.finalLaw.counts k) (z.reference.counts k) (z.finalLaw.positive k)
    (z.reference.positive k) (floor_finite _ _ _ (z.finalLaw.positive k)
      (z.reference.positive k) _ (z.reference_floor k))

private def rate (h : Nat) := 2*(3*(h+1))

private theorem rate_pos (h : Nat) : 0 < rate h :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.zero_lt_succ h))

private theorem bits_upper_closed (xs : List X) (q p : X → Nat) (hq hp hf) (i : Nat) :
    let a := bits xs q p hq hp hf
    ¬LogOrder.lowerCut a (upperNum a i) (upperDen a i) :=
  excludes_upper _ _ hq i

private theorem readout_close (xs : List X) (q p r s : X → Nat)
    (hq : 0<sumMass xs q) (hp : 0<sumMass xs p) (hr : 0<sumMass xs r) (hs : 0<sumMass xs s)
    (fqp : (cost xs q p).finite) (frs : (cost xs r s).finite)
    (i j h F : Nat) (fpos : 0<F) (lateI : h*2 ≤ i) (lateJ : h*2 ≤ j)
    (fq : Floors xs F q) (fp : Floors xs F p) (fr : Floors xs F r) (fs : Floors xs F s)
    (qr : Near xs (mesh (rate h) F xs.length) q r) (ps : Near xs (mesh (rate h) F xs.length) p s) :
    let a := bits xs q p hq hp fqp
    let b := bits xs r s hr hs frs
    CloseFraction h (upperNum a i) (upperDen a i) (upperNum b j) (upperDen b j) := by
  have shifts := both_directions xs q p r s hq hp hr hs fqp frs _ F (rate_pos h) fpos fq fp fr fs qr ps
  exact digits_close _ _ i j h lateI lateJ shifts.1 shifts.2
    (bits_upper_closed xs q p hq hp fqp i) (bits_upper_closed xs r s hr hs frs j)

/-- The scalar real itself: stage k is the normalized upper rational endpoint
of the checked KL value for the kth pair, at digit precision k. -/
def realKL [DecidableEq X] (xs : List X) (distinct : xs.Nodup) (z : InteriorPair xs) : RealName where
  num k := upperNum (stage z k) k
  den k := upperDen (stage z k) k
  positive k := Nat.mul_pos (stage z k).divisor_pos (Nat.pow_pos (by decide))
  cauchy h := by
    let H := mesh (rate h) z.floorBound xs.length
    obtain ⟨A,a⟩ := z.finalLaw.cauchy H
    obtain ⟨B,b⟩ := z.reference.cauchy H
    let T := (A+B)+h*2
    have timeA : A ≤ T := Nat.le_trans (Nat.le_add_right A B) (Nat.le_add_right _ _)
    have timeB : B ≤ T := Nat.le_trans (Nat.le_add_left B A) (Nat.le_add_right _ _)
    have fine : h*2 ≤ T := Nat.le_add_left _ _
    refine ⟨T,fun i j hi hj => ?_⟩
    have qr := a i j (Nat.le_trans timeA hi) (Nat.le_trans timeA hj)
    have ps := b i j (Nat.le_trans timeB hi) (Nat.le_trans timeB hj)
    exact readout_close xs _ _ _ _ (z.finalLaw.positive i) (z.reference.positive i)
      (z.finalLaw.positive j) (z.reference.positive j) _ _ i j h z.floorBound z.floor_pos
      (Nat.le_trans fine hi) (Nat.le_trans fine hj) (z.final_floor i) (z.reference_floor i)
      (z.final_floor j) (z.reference_floor j)
      (fun x hx => coordinate_close xs _ _ H x distinct hx qr)
      (fun x hx => coordinate_close xs _ _ H x distinct hx ps)

private def Eventually (p : Nat → Prop) : Prop := ∃ T, ∀ k, T ≤ k → p k

private theorem together {p q : Nat → Prop} (hp : Eventually p) (hq : Eventually q) :
    Eventually (fun k => p k ∧ q k) := by
  obtain ⟨A,a⟩ := hp
  obtain ⟨B,b⟩ := hq
  exact ⟨A+B,fun k hk => ⟨a k (Nat.le_trans (Nat.le_add_right A B) hk),
    b k (Nat.le_trans (Nat.le_add_left B A) hk)⟩⟩

/-- Positive lower coordinate bounds persist along any representing path,
with only a factor of two lost in the denominator. -/
theorem floor_on_approximants [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (u : LawName xs) (Q : Nat → X → Nat) (approach : Represents xs u Q) (F : Nat)
    (floor : ∀ k, Floors xs F (u.counts k)) :
    ∃ T, ∀ k, T ≤ k → Floors xs (F+F) (Q k) := by
  obtain ⟨T,t⟩ := approach (F+F)
  refine ⟨T,fun k hk i hi => ?_⟩
  let a := u.counts k i
  let A := sumMass xs (u.counts k)
  let b := Q k i
  let B := sumMass xs (Q k)
  have n := coordinate_close xs _ _ (F+F) i distinct hi (t k hk)
  have lower : A*B ≤ a*B*F := by
    have e : F*a*B = a*B*F := by
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    exact e ▸ Nat.mul_le_mul_right B (floor k i hi)
  have doubled := Nat.le_trans (Nat.add_le_add lower lower) ((Nat.mul_add (a*B) F F) ▸ n.1)
  have order : A*B ≤ b*A*(F+F) := Nat.le_of_not_lt fun bad =>
    Nat.not_lt_of_ge doubled (Nat.add_lt_add_right bad (A*B))
  have perm : b*A*(F+F) = A*((F+F)*b) := by
    conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left (perm ▸ order) (u.positive k)

/-- Every pair of rational approximations approaches the same real value.
Early support failures are allowed. At every sufficiently late index,
the original evaluator returns the exhibited value and its normalized digit
is within 1/h of the canonical real name at that index. -/
theorem all_approximations [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (z : InteriorPair xs) (Q P : Nat → X → Nat) (hQ : ∀ k, 0<sumMass xs (Q k))
    (hP : ∀ k, 0<sumMass xs (P k)) (cq : Represents xs z.finalLaw Q)
    (cp : Represents xs z.reference P) (h : Nat) :
    ∃ T, ∀ k, T ≤ k → ∃ a : RationalKL.BitValue,
      RationalKL.evaluate xs (Q k) (P k) (hQ k) (hP k) = some a ∧
      CloseFraction h ((realKL xs distinct z).num k) ((realKL xs distinct z).den k)
        (upperNum a k) (upperDen a k) := by
  let F := z.floorBound+z.floorBound
  let H := mesh (rate h) F xs.length
  have high : z.floorBound ≤ F := Nat.le_add_right _ _
  have fpos := Nat.lt_of_lt_of_le z.floor_pos high
  have fg := together (floor_on_approximants xs distinct _ _ cq _ z.final_floor)
    (floor_on_approximants xs distinct _ _ cp _ z.reference_floor)
  have near := together (cq H) (cp H)
  have tail : Eventually (fun k => h*2 ≤ k) := ⟨h*2,fun _ v => v⟩
  obtain ⟨T,t⟩ := together (together fg near) tail
  refine ⟨T,fun k hk => ?_⟩
  obtain ⟨⟨⟨qFloor,pFloor⟩,⟨nearQ,nearP⟩⟩,late⟩ := t k hk
  have hf := floor_finite xs (Q k) (P k) (hQ k) (hP k) F pFloor
  refine ⟨bits xs (Q k) (P k) (hQ k) (hP k) hf,dite_eq_left hf,?_⟩
  exact readout_close xs _ _ _ _ (z.finalLaw.positive k) (z.reference.positive k)
    (hQ k) (hP k) _ hf k k h F fpos late late (floor_mono xs (z.final_floor k) high)
    (floor_mono xs (z.reference_floor k) high) qFloor pFloor
    (fun i hi => coordinate_close xs _ _ H i distinct hi nearQ)
    (fun i hi => coordinate_close xs _ _ H i distinct hi nearP)

/-- Independent names of both inputs give the same real, at every rational
precision. This equality is on represented values, not intensional functions. -/
theorem independent_names [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (z w : InteriorPair xs) (cq : Represents xs z.finalLaw w.finalLaw.counts)
    (cp : Represents xs z.reference w.reference.counts) :
    SameReal (realKL xs distinct z) (realKL xs distinct w) := by
  intro h
  obtain ⟨T,t⟩ := all_approximations xs distinct z _ _ w.finalLaw.positive w.reference.positive cq cp h
  refine ⟨T,fun k hk => ?_⟩
  obtain ⟨a,ev,close⟩ := t k hk
  have hf := floor_finite xs _ _ (w.finalLaw.positive k) (w.reference.positive k) _ (w.reference_floor k)
  have equal : some (stage w k) = some a := (dite_eq_left hf).symm.trans ev
  rw [←Option.some.inj equal] at close
  exact close

def rationalPair (xs : List X) (q p : X → Nat) (hq : 0<sumMass xs q) (hp : 0<sumMass xs p)
    (F : Nat) (fpos : 0<F) (fq : Floors xs F q) (fp : Floors xs F p) : InteriorPair xs :=
  ⟨RealKLExtension.constantName xs q hq,RealKLExtension.constantName xs p hp,F,fpos,
    fun _ => fq,fun _ => fp⟩

/-- On constant rational input the constructed real uses the legacy value's
own upper digits, with the identical denominator at every precision. -/
theorem rational_calibration [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (q p : X → Nat) (hq : 0<sumMass xs q) (hp : 0<sumMass xs p)
    (F : Nat) (fpos : 0<F) (fq : Floors xs F q) (fp : Floors xs F p) (k : Nat) :
    let z := rationalPair xs q p hq hp F fpos fq fp
    let a := bits xs q p hq hp (floor_finite xs q p hq hp F fp)
    ((realKL xs distinct z).num k = upperNum a k) ∧ ((realKL xs distinct z).den k = upperDen a k) :=
  ⟨rfl,rfl⟩


private def tailIndex (A k : Nat) := if A ≤ k then k else A

private theorem tailIndex_ge (A k : Nat) : A ≤ tailIndex A k := by
  unfold tailIndex
  split
  next yes => exact yes
  next => exact Nat.le_refl A

/-- Replace the finitely many prefix entries by the first uniformly interior
entry, retaining the original indices at every subsequent precision. -/
def tail (xs : List X) (v : LawName xs) (A : Nat) : LawName xs where
  counts k := v.counts (tailIndex A k)
  positive k := v.positive _
  cauchy h := by
    obtain ⟨T,t⟩ := v.cauchy h
    refine ⟨A+T,fun i j hi hj => ?_⟩
    have ai := Nat.le_trans (Nat.le_add_right A T) hi
    have aj := Nat.le_trans (Nat.le_add_right A T) hj
    change CloseLaw xs h (v.counts (tailIndex A i)) (v.counts (tailIndex A j))
    rw [tailIndex,ite_eq_left ai,tailIndex,ite_eq_left aj]
    exact t i j (Nat.le_trans (Nat.le_add_left T A) hi) (Nat.le_trans (Nat.le_add_left T A) hj)

theorem tail_represents (xs : List X) (v : LawName xs) (A : Nat) :
    Represents xs v (tail xs v A).counts := by
  intro h
  refine ⟨A,fun k hk => ?_⟩
  change CloseLaw xs h (v.counts k) (v.counts (tailIndex A k))
  rw [tailIndex,ite_eq_left hk]
  exact fun _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem preserve_approach (xs : List X) (v : LawName xs) (A : Nat) (Q : Nat → X → Nat)
    (approach : Represents xs v Q) : Represents xs (tail xs v A) Q := by
  intro h
  obtain ⟨T,t⟩ := approach h
  refine ⟨A+T,fun k hk => ?_⟩
  change CloseLaw xs h (v.counts (tailIndex A k)) (Q k)
  rw [tailIndex,ite_eq_left (Nat.le_trans (Nat.le_add_right A T) hk)]
  exact t k (Nat.le_trans (Nat.le_add_left T A) hk)

private theorem finite_floors (is : List X) (N : Nat → Nat) (q : Nat → X → Nat)
    (pos : ∀ i, i ∈ is → ∃ d A : Nat, ∀ k, A ≤ k → N k ≤ d*q k i) :
    ∃ F T : Nat, 0<F ∧ ∀ k, T ≤ k → ∀ i, i ∈ is → N k ≤ F*q k i := by
  induction is with
  | nil => exact ⟨1,0,Nat.zero_lt_one,fun _ _ _ hi => nomatch hi⟩
  | cons x xs ih =>
    obtain ⟨d,A,a⟩ := pos x (.head _)
    obtain ⟨F,B,fpos,b⟩ := ih (fun i hi => pos i (.tail _ hi))
    refine ⟨d+F,A+B,Nat.lt_of_lt_of_le fpos (Nat.le_add_left _ _),fun k hk i hi => ?_⟩
    cases hi with
    | head =>
      exact Nat.le_trans (a k (Nat.le_trans (Nat.le_add_right A B) hk))
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    | tail _ hm =>
      exact Nat.le_trans (b k (Nat.le_trans (Nat.le_add_left B A) hk) i hm)
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- The explicit common interior floor is obtainable on a tail from witnessed
positive limiting mass of each listed atom. This finite combination selects no
real number and assumes no uniform floor on the original names. -/
theorem positive_interior [DecidableEq X] (xs : List X) (distinct : xs.Nodup) (q p : LawName xs)
    (qpos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) q.counts)
    (ppos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) p.counts) :
    ∃ z : InteriorPair xs, Represents xs q z.finalLaw.counts ∧ Represents xs p z.reference.counts ∧
      (∀ Q, Represents xs q Q → Represents xs z.finalLaw Q) ∧
      (∀ P, Represents xs p P → Represents xs z.reference P) := by
  have floor (v : LawName xs)
      (pos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) v.counts) :
      ∃ F T : Nat, 0<F ∧ ∀ k, T ≤ k → Floors xs F (v.counts k) := by
    apply finite_floors
    intro i hi
    obtain ⟨d,A,a⟩ := pos i hi
    refine ⟨d,A,fun k hk => ?_⟩
    have b := a k hk
    rw [singleton_event _ _ _ distinct hi,Nat.mul_comm] at b
    exact b
  obtain ⟨F,A,fpos,f⟩ := floor q qpos
  obtain ⟨G,B,_,g⟩ := floor p ppos
  let T := A+B
  have qf k : Floors xs (F+G) ((tail xs q T).counts k) := floor_mono xs
    (f (tailIndex T k) (Nat.le_trans (Nat.le_add_right A B) (tailIndex_ge T k))) (Nat.le_add_right _ _)
  have pf k : Floors xs (F+G) ((tail xs p T).counts k) := floor_mono xs
    (g (tailIndex T k) (Nat.le_trans (Nat.le_add_left B A) (tailIndex_ge T k))) (Nat.le_add_left _ _)
  exact ⟨⟨tail xs q T,tail xs p T,F+G,Nat.lt_of_lt_of_le fpos (Nat.le_add_right _ _),qf,pf⟩,
    tail_represents xs q T,tail_represents xs p T,preserve_approach xs q T,preserve_approach xs p T⟩


/-- Finite-valued extension on the whole strict interior of the represented
simplex, including two independently varying irrational laws. Every supported
tail observation uses the original RationalKL evaluator. -/
theorem positive_interior_limit [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (q p : LawName xs)
    (qpos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) q.counts)
    (ppos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) p.counts) :
    ∃ v : RealName, ∀ (Q P : Nat → X → Nat)
      (hQ : ∀ k, 0<sumMass xs (Q k)) (hP : ∀ k, 0<sumMass xs (P k)),
      Represents xs q Q → Represents xs p P → ∀ h, ∃ T, ∀ k, T ≤ k →
        ∃ a : RationalKL.BitValue, RationalKL.evaluate xs (Q k) (P k) (hQ k) (hP k) = some a ∧
          CloseFraction h (v.num k) (v.den k) (upperNum a k) (upperDen a k) := by
  obtain ⟨z,_,_,onQ,onP⟩ := positive_interior xs distinct q p qpos ppos
  exact ⟨realKL xs distinct z,fun Q P hQ hP cq cp h =>
    all_approximations xs distinct z Q P hQ hP (onQ Q cq) (onP P cp) h⟩

/-- A shared floor for any two strictly positive rational laws, including
when their histogram totals and presentations differ. -/
theorem rational_floors (xs : List X) (q p : X → Nat)
    (qpos : ∀ i, i ∈ xs → 0<q i) (ppos : ∀ i, i ∈ xs → 0<p i) :
    let F := sumMass xs q + sumMass xs p
    Floors xs F q ∧ Floors xs F p :=
  ⟨fun i hi => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (qpos i hi)),
   fun i hi => Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (ppos i hi))⟩


private theorem triangle_half {x A y B z C h : Nat} (hB : 0<B)
    (l : x*B*(h+h) ≤ y*A*(h+h)+A*B) (r : y*C*(h+h) ≤ z*B*(h+h)+B*C) :
    x*C*h ≤ z*A*h+A*C := by
  have total : (x*C*(h+h))*B ≤ (z*A*(h+h)+A*C+A*C)*B := calc
    (x*C*(h+h))*B = (x*B*(h+h))*C := by
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ (y*A*(h+h)+A*B)*C := Nat.mul_le_mul_right _ l
    _ = y*C*(h+h)*A+(A*C)*B := by
      rw [dist_right]
      apply sum_eq
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ (z*B*(h+h)+B*C)*A+(A*C)*B := Nat.add_le_add_right (Nat.mul_le_mul_right _ r) _
    _ = (z*A*(h+h)+A*C+A*C)*B := by
      rw [dist_right,dist_right,dist_right]
      apply congrArg (·+(A*C)*B)
      apply sum_eq
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have bound := Nat.le_of_mul_le_mul_right total hB
  rw [Nat.mul_add,Nat.mul_add] at bound
  have join : (z*A*h+z*A*h)+A*C+A*C = (z*A*h+A*C)+(z*A*h+A*C) := by
    conv => lhs; simp only [Nat.add_assoc,add_left_comm,Nat.add_comm]
    all_goals conv => rhs; simp only [Nat.add_assoc,add_left_comm,Nat.add_comm]
  exact Nat.le_of_not_lt fun bad => Nat.not_lt_of_ge (join ▸ bound) (Nat.add_lt_add bad bad)

private theorem flip {x A y B h : Nat} (p : CloseFraction h x A y B) : CloseFraction h y B x A :=
  ⟨(Nat.mul_comm A B) ▸ p.2,(Nat.mul_comm A B) ▸ p.1⟩

private theorem triangle {x A y B z C h : Nat} (hB : 0<B)
    (l : CloseFraction (h+h) x A y B) (r : CloseFraction (h+h) y B z C) :
    CloseFraction h x A z C :=
  ⟨triangle_half hB l.1 r.1,(Nat.mul_comm C A) ▸ triangle_half hB (flip r).1 (flip l).1⟩

/-- A candidate real must recover the original evaluator under every
independent rational approximation of the two probability inputs. -/
def IsLimit (xs : List X) (q p : LawName xs) (v : RealName) : Prop :=
  ∀ (Q P : Nat → X → Nat) (hQ : ∀ k, 0<sumMass xs (Q k)) (hP : ∀ k, 0<sumMass xs (P k)),
    Represents xs q Q → Represents xs p P → ∀ h, ∃ T, ∀ k, T ≤ k →
      ∃ a : RationalKL.BitValue, RationalKL.evaluate xs (Q k) (P k) (hQ k) (hP k) = some a ∧
        CloseFraction h (v.num k) (v.den k) (upperNum a k) (upperDen a k)

theorem limit_unique (xs : List X) (q p : LawName xs) {u v : RealName}
    (hu : IsLimit xs q p u) (hv : IsLimit xs q p v) : SameReal u v := by
  intro h
  have self (w : LawName xs) : Represents xs w w.counts := fun _ =>
    ⟨0,fun _ _ _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩
  obtain ⟨T,t⟩ := together (hu _ _ q.positive p.positive (self q) (self p) (h+h))
    (hv _ _ q.positive p.positive (self q) (self p) (h+h))
  refine ⟨T,fun k hk => ?_⟩
  obtain ⟨⟨a,e,ac⟩,⟨b,f,bc⟩⟩ := t k hk
  have eq := Option.some.inj (e.symm.trans f)
  rw [←eq] at bc
  exact triangle (Nat.mul_pos a.divisor_pos (Nat.pow_pos (by decide))) ac (flip bc)

/-- Existence and uniqueness request only positive mass witnesses for the
finitely many source and reference coordinates. -/
theorem interior_determination [DecidableEq X] (xs : List X) (distinct : xs.Nodup) (q p : LawName xs)
    (qpos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) q.counts)
    (ppos : ∀ i, i ∈ xs → RealKLExtension.PositiveLimit xs (fun x => decide (x=i)) p.counts) :
    ∃ v : RealName, IsLimit xs q p v ∧ ∀ w, IsLimit xs q p w → SameReal v w := by
  obtain ⟨v,hv⟩ := positive_interior_limit xs distinct q p qpos ppos
  exact ⟨v,hv,fun _ hw => limit_unique xs q p hv hw⟩

#print axioms IsLimit
#print axioms limit_unique
#print axioms interior_determination
#print axioms near_ratio_power
#print axioms weight_motion
#print axioms cell_change
#print axioms product_change
#print axioms mesh
#print axioms grid_bound
#print axioms shift
#print axioms rescaled_cut
#print axioms bits
#print axioms Floors
#print axioms Near
#print axioms Shifts
#print axioms interior_modulus
#print axioms singleton_event
#print axioms coordinate_close
#print axioms RealName
#print axioms SameReal
#print axioms upperNum
#print axioms upperDen
#print axioms InteriorPair
#print axioms stage
#print axioms realKL
#print axioms floor_on_approximants
#print axioms all_approximations
#print axioms independent_names
#print axioms rationalPair
#print axioms rational_calibration
#print axioms tail
#print axioms tail_represents
#print axioms preserve_approach
#print axioms positive_interior
#print axioms positive_interior_limit
#print axioms rational_floors

end Edition.InteriorKL

namespace Edition.InteriorKL
/-- Public finite-sample bound for tests indexed by neighborhoods. This is
the same kernel proof used in the Cauchy-name construction above. -/
theorem observed_digit_bound {X : Type u} (xs : List X) (q p r s : X → Nat)
    (hq : 0<Optimization.sumMass xs q) (hp : 0<Optimization.sumMass xs p)
    (hr : 0<Optimization.sumMass xs r) (hs : 0<Optimization.sumMass xs s)
    (fqp : (Optimization.cost xs q p).finite) (frs : (Optimization.cost xs r s).finite)
    (i j h F : Nat) (fpos : 0<F) (lateI : h*2 ≤ i) (lateJ : h*2 ≤ j)
    (fq : Floors xs F q) (fp : Floors xs F p) (fr : Floors xs F r) (fs : Floors xs F s)
    (qr : Near xs (mesh (2*(3*(h+1))) F xs.length) q r) (ps : Near xs (mesh (2*(3*(h+1))) F xs.length) p s) :
    let a := bits xs q p hq hp fqp
    let b := bits xs r s hr hs frs
    RealKLExtension.CloseFraction h (upperNum a i) (upperDen a i) (upperNum b j) (upperDen b j) :=
  readout_close xs q p r s hq hp hr hs fqp frs i j h F fpos lateI lateJ fq fp fr fs qr ps
theorem reference_floor_finite {X : Type u} (xs : List X) (q p : X → Nat)
    (hq : 0<Optimization.sumMass xs q) (hp : 0<Optimization.sumMass xs p)
    (F : Nat) (floor : Floors xs F p) : (Optimization.cost xs q p).finite :=
  floor_finite xs q p hq hp F floor
end Edition.InteriorKL
#print axioms Edition.InteriorKL.observed_digit_bound
#print axioms Edition.InteriorKL.reference_floor_finite
