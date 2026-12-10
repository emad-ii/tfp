import Edition.MixedSmoothing
set_option genInjectivity false

namespace Edition.GridLower
open Optimization MixedSmoothing
open Arithmetic (mul_assoc)
universe u
variable {X : Type u}

/-- A raw-count presentation of the common uniform smoothing. -/
def smooth (L : List X) (u : Nat) (q : X → Nat) (i : X) := u*L.length*q i + sumMass L q

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]

private theorem const_sum (L : List X) (c : Nat) : sumMass L (fun _ => c)=L.length*c := by
  induction L with
  | nil => exact (Nat.zero_mul _).symm
  | cons i xs ih =>
    change c + sumMass xs (fun _ => c) = xs.length.succ*c
    rw [ih,Nat.succ_mul,Nat.add_comm]

private theorem len_pos (L : List X) (q : X → Nat) (hq : 0<sumMass L q) : 0<L.length := by
  cases L with
  | nil => exact False.elim (Nat.lt_irrefl _ hq)
  | cons _ _ => exact Nat.zero_lt_succ _

private theorem full_sum (L : List X) (q : X → Nat) (nonempty : 0<L.length)
    (full : ∀ i, i∈L → 0<q i) : 0<sumMass L q := by
  cases L with
  | nil => exact False.elim (Nat.lt_irrefl _ nonempty)
  | cons i xs => exact Nat.lt_of_lt_of_le (full i (.head _)) (Nat.le_add_right _ _)

private theorem sum_congr (L : List X) (q r : X → Nat) (eq : ∀ i, q i = r i) :
    sumMass L q=sumMass L r := by
  induction L with
  | nil => rfl
  | cons i xs ih => exact (congrArg (· + sumMass xs q) (eq i)).trans (congrArg (r i + ·) ih)

private theorem prod_congr (L : List X) (q r p s : X → Nat) (eq : ∀ i, q i=r i)
    (ep : ∀ i, p i=s i) : weightProduct L q p = weightProduct L r s := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change p i^q i * _ = s i^r i * _
    rw [ep i,eq i,ih]

private theorem cut_congr (L : List X) (q r p s : X → Nat) (eq : ∀ i, q i = r i)
    (ep : ∀ i, p i=s i) (hq hp f hr hs g m n) :
    LogOrder.lowerCut (RationalKL.finiteValue L q p hq hp f) m n →
    LogOrder.lowerCut (RationalKL.finiteValue L r s hr hs g) m n := by
  intro hit
  have h := (LogOrder.bracket_cut_iff (RationalKL.reciprocal L q p hq hp f) _ hq m n).mp hit
  apply (LogOrder.bracket_cut_iff (RationalKL.reciprocal L r s hr hs g) _ hr m n).mpr
  change (cost L q p).denominator^n*2^(m*sumMass L q)<(cost L q p).numerator^n at h
  change (cost L r s).denominator^n*2^(m*sumMass L r)<(cost L r s).numerator^n
  dsimp only [cost] at h ⊢
  rw [sum_congr L q r eq,sum_congr L p s ep,prod_congr L q r q r eq eq,
    prod_congr L q r p s eq ep] at h
  exact h

private theorem factor_pos {a b : Nat} (h : 0<a*b) : 0<b := by
  cases b with
  | zero => exact False.elim (Nat.lt_irrefl 0 ((Nat.mul_zero _) ▸ h))
  | succ n => exact Nat.zero_lt_succ _

theorem cut_transfer (L : List X) (q p : X → Nat) (F k m n : Nat)
    (hq : 0<sumMass L q) (hp : 0<sumMass L p) (f : (cost L q p).finite)
    (fp : 0<F) (floor : ∀ i, i∈L → 0<q i → sumMass L p ≤ F*p i)
    (margin : m+n*allowance F k ≤ weight F k)
    (lo : LogOrder.lowerCut (RationalKL.finiteValue L q p hq hp f) (m+1) n) :
    let u := weight F k
    let x := smooth L u q
    let y := smooth L u p
    ∃ hx hy fx, LogOrder.lowerCut (RationalKL.finiteValue L x y hx hy fx) m n := by
  let A := sumMass L q
  let B := sumMass L p
  let l := L.length
  let u := weight F k
  let Q := fun i => (l*B)*q i
  let P := fun i => (l*A)*p i
  let w : X → Nat := fun _ => A*B
  let N := l*(A*B)
  have hl : 0<l := len_pos L q hq
  have hN : 0<N := Nat.mul_pos hl (Nat.mul_pos hq hp)
  have gq : sumMass L Q=N := by
    change sumMass L (fun i => (l*B)*q i) = l*(A*B)
    rw [mass_rescale,mul_assoc,Nat.mul_comm B (sumMass L q)]
  have gp : sumMass L P=N := by
    change sumMass L (fun i => (l*A)*p i) = l*(A*B)
    rw [mass_rescale,mul_assoc]
  have gw : sumMass L w=N := const_sum L (A*B)
  have full : ∀ i, i∈L → 0<w i := fun _ _ => Nat.mul_pos hq hp
  have gf : (cost L Q P).finite := (cost_finite_iff L Q P (gq ▸ hN)).mpr fun i hi h =>
    Nat.mul_pos (Nat.mul_pos hl hq) ((cost_finite_iff L q p hq).mp f i hi (factor_pos h))
  have floor' : ∀ i, i∈L → 0<Q i → w i≤F*P i := by
    intro i hi hqi
    have a := Nat.mul_le_mul_left A (floor i hi (factor_pos hqi))
    have b := Nat.le_trans a (Nat.le_mul_of_pos_left _ hl)
    change A*B ≤ F*((l*A)*p i)
    calc
      A*B ≤ l*(A*(F*p i)) := b
      _ = _ := by
        conv => lhs; simp only [mul_assoc,Nat.mul_comm,lc]
        all_goals conv => rhs; simp only [mul_assoc,Nat.mul_comm,lc]
  have raised := (InteriorKL.rescaled_cut L q p (l*B) (l*A) (Nat.mul_pos hl hp)
    (Nat.mul_pos hl hq) hq hp f (gq ▸ hN) (gp ▸ hN) gf (m+1) n).mpr lo
  obtain ⟨hX,hY,value,eval,hit⟩ := lower_reading L F k N m n Q P w gq gp gw hN fp floor' full margin gf raised
  let x := smooth L u q
  let y := smooth L u p
  have allx (i : X) : 0<x i := Nat.lt_of_lt_of_le hq (Nat.le_add_left _ _)
  have ally (i : X) : 0<y i := Nat.lt_of_lt_of_le hp (Nat.le_add_left _ _)
  have hx := full_sum L x hl (fun i _ => allx i)
  have hy := full_sum L y hl (fun i _ => ally i)
  have fx := (cost_finite_iff L x y hx).mpr (fun i _ _ => ally i)
  let v := fun i => B*x i
  let t := fun i => A*y i
  have eqV (i : X) : blend u Q w i=v i := by
    change u*((l*B)*q i)+A*B = B*((u*l)*q i+A)
    rw [Nat.mul_add]
    conv => lhs; simp only [mul_assoc,Nat.mul_comm,lc]
    all_goals conv => rhs; simp only [mul_assoc,Nat.mul_comm,lc]
  have eqT (i : X) : blend u P w i=t i := by
    change u*((l*A)*p i)+A*B = A*((u*l)*p i+B)
    rw [Nat.mul_add]
    conv => lhs; simp only [mul_assoc,Nat.mul_comm,lc]
    all_goals conv => rhs; simp only [mul_assoc,Nat.mul_comm,lc]
  have hv := (sum_congr L _ _ eqV) ▸ hX
  have ht := (sum_congr L _ _ eqT) ▸ hY
  have ft := (cost_finite_iff L v t hv).mpr fun i _ _ => Nat.mul_pos hq (ally i)
  have outF := (cost_finite_iff L (blend u Q w) (blend u P w) hX).mpr
    (fun i hi _ => Nat.lt_of_lt_of_le (full i hi) (Nat.le_add_left _ _))
  have ev : RationalKL.evaluate L (blend u Q w) (blend u P w) hX hY =
    some (RationalKL.finiteValue L _ _ hX hY outF) := dite_eq_left outF
  rw [← Option.some.inj (ev.symm.trans eval)] at hit
  have seen := cut_congr L _ _ _ _ eqV eqT hX hY outF hv ht ft m n hit
  exact ⟨hx,hy,fx,(InteriorKL.rescaled_cut L x y B A hp hq hx hy fx hv ht ft m n).mp seen⟩

theorem evaluate_transfer (L : List X) (q p : X → Nat) (F k m n : Nat)
    (hq : 0<sumMass L q) (hp : 0<sumMass L p) (f : (cost L q p).finite)
    (fp : 0<F) (floor : ∀ i, i∈L → 0<q i → sumMass L p ≤ F*p i)
    (margin : m+n*allowance F k ≤ weight F k)
    (lo : LogOrder.lowerCut (RationalKL.finiteValue L q p hq hp f) (m+1) n) :
    let u := weight F k
    let x := smooth L u q
    let y := smooth L u p
    ∃ hx hy a, RationalKL.evaluate L x y hx hy = some a ∧ LogOrder.lowerCut a m n := by
  obtain ⟨hx,hy,fx,hit⟩ := cut_transfer L q p F k m n hq hp f fp floor margin lo
  exact ⟨hx,hy,_,dite_eq_left fx,hit⟩

end Edition.GridLower
#print axioms Edition.GridLower.cut_transfer
#print axioms Edition.GridLower.evaluate_transfer
