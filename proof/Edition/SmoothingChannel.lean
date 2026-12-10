import Edition.FaceNames

set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.SmoothingChannel

open Optimization RealKLExtension
open Arithmetic (mul_assoc)
universe v
variable {X : Type v}

private theorem addTimes (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
private theorem addLeft (a b c : Nat) : a+(b+c)=b+(a+c) := by
  rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]

theorem linearMass (L : List X) (a b : Nat) (p q : X → Nat) :
    sumMass L (fun i => a*p i+b*q i) = a*sumMass L p+b*sumMass L q := by
  induction L with
  | nil => rfl
  | cons i tail ih =>
    change (a*p i+b*q i)+_ = a*(p i+_)+b*(q i+_)
    rw [ih,Nat.mul_add,Nat.mul_add]
    conv => lhs; simp only [Nat.add_assoc,addLeft,Nat.add_comm]
    all_goals conv => rhs; simp only [Nat.add_assoc,addLeft,Nat.add_comm]

theorem ones (L : List X) : sumMass L (fun _ => 1) = L.length := by
  induction L with
  | nil => rfl
  | cons i xs ih => exact (congrArg (1+·) ih).trans (Nat.add_comm _ _)

/-- Count matrix for a shared replacement by the fixed histogram w.
Its normalized output is (u q_hat + w_hat)/(u+1). -/
def mix (L : List X) (u : Nat) (w q : X → Nat) (i : X) :=
  (u*sumMass L w)*q i + (sumMass L q)*w i

theorem mixTotal (L : List X) (u : Nat) (w q : X → Nat) :
    sumMass L (mix L u w q) = ((u+1)*sumMass L w)*sumMass L q := by
  unfold mix
  rw [linearMass,Nat.succ_mul,addTimes,Nat.mul_comm (sumMass L q)]

def smooth (L : List X) (u : Nat) (q : X → Nat) (i : X) :=
  u*L.length*q i + sumMass L q

theorem uniform (L : List X) (u : Nat) (q : X → Nat) (i : X) :
    mix L u (fun _ => 1) q i=smooth L u q i := by
  unfold mix smooth
  rw [ones,Nat.mul_one]

theorem smoothTotal (L : List X) (u : Nat) (q : X → Nat) :
    sumMass L (smooth L u q) = ((u+1)*L.length)*sumMass L q := by
  rw [←FaceNames.congrSum L _ _ (fun i _ => uniform L u q i),mixTotal,ones]

section Matrix
variable [DecidableEq X]

def kernel (u W : Nat) (w : X → Nat) (i j : X) :=
  (if decide (j=i) then u*W else 0)+w j

theorem rows (L : List X) (distinct : L.Nodup) (u : Nat) (w : X → Nat) :
    RationalChain.RowTotal L L (kernel u (sumMass L w) w) ((u+1)*sumMass L w) := by
  intro i hi
  let q (j : X) := if decide (j=i) then 1 else 0
  have e (j : X) : kernel u (sumMass L w) w i j=(u*sumMass L w)*q j+1*w j := by
    unfold q kernel
    rw [Nat.one_mul]
    cases decide (j=i) with
    | false => rfl
    | true => exact congrArg (· + w j) (Nat.mul_one _).symm
  rw [FaceNames.congrSum L _ _ (fun j _ => e j),linearMass,Nat.one_mul]
  have single : sumMass L q=1 := InteriorKL.singleton_event L (fun _ => 1) i distinct hi
  rw [single,Nat.mul_one,Nat.succ_mul]

theorem output_at (L : List X) (distinct : L.Nodup) (u : Nat) (w q : X → Nat) (j : X) (hj : j∈L) :
    RationalChain.output L q (kernel u (sumMass L w) w) j = mix L u w q j := by
  let col (i : X) := if decide (i=j) then q i else 0
  have e (i : X) : q i*kernel u (sumMass L w) w i j =
      (u*sumMass L w)*col i+w j*q i := by
    unfold col kernel
    rw [Nat.mul_add,Nat.mul_comm (w j)]
    by_cases h : i=j
    · cases h
      rw [decide_eq_true (Eq.refl j)]
      exact congrArg (· + q j*w j) (Nat.mul_comm _ _)
    · rw [decide_eq_false h,decide_eq_false (fun he => h (Eq.symm he))]
      rfl
  change sumMass L _ = _
  rw [FaceNames.congrSum L _ _ (fun i _ => e i),linearMass]
  have single : sumMass L col=q j := InteriorKL.singleton_event L q j distinct hj
  rw [single,mix,Nat.mul_comm (w j)]

omit [DecidableEq X] in
private theorem weightCong (L : List X) (q r p s : X → Nat)
    (hq : ∀ i∈L, q i=r i) (hp : ∀ i∈L, p i=s i) :
    weightProduct L q p=weightProduct L r s := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change p i^q i*_ = s i^r i*_
    rw [hp i (.head _),hq i (.head _),ih (fun j h => hq j (.tail _ h)) (fun j h => hp j (.tail _ h))]

omit [DecidableEq X] in
private theorem costCong (L : List X) (q r p s : X → Nat)
    (hq : ∀ i∈L, q i=r i) (hp : ∀ i∈L, p i=s i) : cost L q p=cost L r s := by
  unfold cost
  rw [FaceNames.congrSum L q r hq,FaceNames.congrSum L p s hp,weightCong L q r q r hq hq,weightCong L q r p s hq hp]

theorem data_processing (L : List X) (distinct : L.Nodup) (hlen : 0<L.length) (u : Nat)
    (w q p : X → Nat) (hw : 0<sumMass L w) :
    (cost L (mix L u w q) (mix L u w p)).below ((cost L q p).power ((u+1)*sumMass L w)) := by
  have h := RationalChain.channel_data_processing L L q p _ _ (rows L distinct u w)
    (Nat.mul_pos (Nat.zero_lt_succ _) hw) hlen
  rw [costCong L _ _ _ _ (output_at L distinct u w q) (output_at L distinct u w p)] at h
  exact h

private theorem powCompose (x a b : Nat) : (x^a)^b=x^(a*b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]

private theorem powerTransport {out src : Ratio} {k n : Nat} (h : out.below (src.power k)) :
    out.numerator^n*src.denominator^(k*n) ≤ src.numerator^(k*n)*out.denominator^n := by
  change out.numerator*src.denominator^k ≤ src.numerator^k*out.denominator at h
  have t := Nat.pow_le_pow_left h n
  rw [product_power,product_power,powCompose,powCompose] at t
  exact t

theorem raw_cut (L : List X) (distinct : L.Nodup) (hlen : 0<L.length) (u : Nat) (q p : X → Nat)
    (hq : 0<sumMass L q) (hp : 0<sumMass L p) (raw : (cost L q p).finite)
    (sq : 0<sumMass L (smooth L u q)) (sp : 0<sumMass L (smooth L u p)) (sf : (cost L (smooth L u q) (smooth L u p)).finite) :
    ∀ m n, LogOrder.lowerCut (RationalKL.finiteValue L _ _ sq sp sf) m n →
      LogOrder.lowerCut (RationalKL.finiteValue L q p hq hp raw) m n := by
  have h := data_processing L distinct hlen u (fun _ => 1) q p ((ones L).symm ▸ hlen)
  rw [ones,costCong L _ _ _ _ (fun i _ => uniform L u q i) (fun i _ => uniform L u p i)] at h
  apply (LogOrder.bit_order_iff _ _ _ _ sq hq).mpr
  change (cost L (smooth L u q) (smooth L u p)).numerator^(sumMass L q)*(cost L q p).denominator^(sumMass L (smooth L u q)) ≤
    (cost L q p).numerator^(sumMass L (smooth L u q))*(cost L (smooth L u q) (smooth L u p)).denominator^(sumMass L q)
  rw [smoothTotal]
  exact powerTransport h

theorem extended_raw (L : List X) (distinct : L.Nodup) (hlen : 0<L.length) (u : Nat) (q p : X → Nat)
    (hq : 0<sumMass L q) (hp : 0<sumMass L p)
    (sq : 0<sumMass L (smooth L u q)) (sp : 0<sumMass L (smooth L u p)) (sf : (cost L (smooth L u q) (smooth L u p)).finite)
    (m n : Nat) (hit : LogOrder.lowerCut (RationalKL.finiteValue L _ _ sq sp sf) m n) :
    RationalKL.evaluate L q p hq hp=none ∨ ∃ a, RationalKL.evaluate L q p hq hp=some a ∧ LogOrder.lowerCut a m n := by
  cases Nat.lt_or_ge 0 (cost L q p).denominator with
  | inl fin => exact Or.inr ⟨_,dite_eq_left fin,raw_cut L distinct hlen u q p hq hp fin sq sp sf m n hit⟩
  | inr z => exact Or.inl (dite_eq_right (Nat.not_lt_of_ge z))

end Matrix
end Edition.SmoothingChannel

#print axioms Edition.SmoothingChannel.linearMass
#print axioms Edition.SmoothingChannel.ones
#print axioms Edition.SmoothingChannel.mix
#print axioms Edition.SmoothingChannel.mixTotal
#print axioms Edition.SmoothingChannel.smooth
#print axioms Edition.SmoothingChannel.uniform
#print axioms Edition.SmoothingChannel.smoothTotal
#print axioms Edition.SmoothingChannel.kernel
#print axioms Edition.SmoothingChannel.rows
#print axioms Edition.SmoothingChannel.output_at
#print axioms Edition.SmoothingChannel.data_processing
#print axioms Edition.SmoothingChannel.raw_cut
#print axioms Edition.SmoothingChannel.extended_raw
