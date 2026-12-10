import Edition.Optimization
set_option genInjectivity false

namespace Edition.MixedLift
open Optimization Arithmetic
universe u
variable {X : Type u}

def extend (b : Nat) (f : X → Nat) : Option X → Nat
  | none => b
  | some x => f x

def alphabet (U : List X) : List (Option X) := none :: U.map some
def first (N : Nat) (q : X → Nat) := extend (2*N) q
def second (N : Nat) (q : X → Nat) := extend N (fun x => 2*q x)
def reference (U V : List X) (p : X → Nat) :=
  extend (2*sumMass (U++V) p + sumMass V p) p

theorem sumAppend (U V : List X) (f : X → Nat) :
    sumMass (U++V) f = sumMass U f + sumMass V f := by
  induction U with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => change f x + sumMass (xs++V) f = (f x+sumMass xs f)+sumMass V f
                    rw [ih,Nat.add_assoc]

theorem sumZero (V : List X) (q : X → Nat) (zero : ∀ x ∈ V, q x=0) : sumMass V q=0 := by
  induction V with
  | nil => rfl
  | cons x xs ih => change q x + sumMass xs q=0
                    rw [zero _ (.head _),Nat.zero_add,ih (fun i hi => zero i (.tail _ hi))]

theorem productAppend (U V : List X) (q p : X → Nat) (zero : ∀ x ∈ V, q x=0) :
    weightProduct (U++V) q p = weightProduct U q p := by
  have tail : weightProduct V q p=1 := by
    induction V with
    | nil => rfl
    | cons x xs ih => change p x ^ q x * weightProduct xs q p=1
                      rw [zero _ (.head _),Nat.pow_zero,Nat.one_mul,ih (fun i hi => zero i (.tail _ hi))]
  induction U with
  | nil => exact tail
  | cons x xs ih => exact congrArg (p x ^ q x * ·) ih

theorem mapMass (xs : List X) (b : Nat) (f : X → Nat) :
    sumMass (xs.map some) (extend b f) = sumMass xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x+·) ih

theorem mapProd (xs : List X) (a b : Nat) (q p : X → Nat) :
    weightProduct (xs.map some) (extend a q) (extend b p) = weightProduct xs q p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (p x ^ q x * ·) ih

theorem lifted (U : List X) (a b : Nat) (q p : X → Nat) :
    cost (alphabet U) (extend a q) (extend b p) =
      ⟨(a^a * weightProduct U q q) * (b+sumMass U p)^(a+sumMass U q),
       (b^a * weightProduct U q p) * (a+sumMass U q)^(a+sumMass U q)⟩ := by
  unfold cost
  change (⟨a^a*weightProduct (U.map some) (extend a q) (extend a q) *
            (b+sumMass (U.map some) (extend b p))^(a+sumMass (U.map some) (extend a q)),
          b^a*weightProduct (U.map some) (extend a q) (extend b p) *
            (a+sumMass (U.map some) (extend a q))^(a+sumMass (U.map some) (extend a q))⟩ : Ratio) = _
  rw [mapMass,mapMass,mapProd,mapProd]

private theorem powMultiple (a n k : Nat) : a^(k*n) = (a^n)^k := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.pow_zero,Nat.pow_zero]
  | succ k ih => rw [Nat.succ_mul,power_add,ih,Nat.pow_succ]

private theorem twoPlus (n : Nat) : 2*n+n=3*n := (Nat.succ_mul 2 n).symm

private inductive Word where
  | unit | atom (i : Nat) | mul (a b : Word) | pow (a : Word) (k : Nat)

private def lookup : List Nat → Nat → Nat
  | [], _ => 1
  | a::_, 0 => a
  | _::v, i+1 => lookup v i

private def run (v : List Nat) : Word → Nat
  | .unit => 1
  | .atom i => lookup v i
  | .mul a b => run v a * run v b
  | .pow a k => (run v a)^k

private def count : Word → Nat
  | .unit => 0
  | .atom 0 => 1
  | .atom (_+1) => 0
  | .mul a b => count a + count b
  | .pow a k => k * count a

private def shift : Word → Word
  | .unit => .unit
  | .atom 0 => .unit
  | .atom (i+1) => .atom i
  | .mul a b => .mul (shift a) (shift b)
  | .pow a k => .pow (shift a) k

private theorem factor (v : Nat) (vs : List Nat) (e : Word) :
    run (v::vs) e = v^(count e) * run vs (shift e) := by
  induction e with
  | unit => rfl
  | atom i => cases i with
              | zero => exact ((congrArg (·*1) (Nat.one_mul v)).trans (Nat.mul_one v)).symm
              | succ i => exact (Nat.one_mul _).symm
  | mul a b ia ib =>
    change run (v::vs) a * run (v::vs) b = v^(count a+count b) * (run vs (shift a)*run vs (shift b))
    rw [ia,ib,power_add,shuffle]
  | pow a k ih =>
    change (run (v::vs) a)^k = v^(k*count a)*(run vs (shift a))^k
    rw [ih,product_power,powMultiple]

private theorem runNil (e : Word) : run [] e = 1 := by
  induction e with
  | unit | atom => rfl
  | mul a b ia ib => change run [] a * run [] b = 1
                     rw [ia,ib]
  | pow a k ih => change (run [] a)^k = 1
                  rw [ih,Nat.one_pow]

private def counts : Nat → Word → List Nat
  | 0, _ => []
  | n+1, e => count e :: counts n (shift e)

private theorem certified (vs : List Nat) (a b : Word) (same : counts vs.length a = counts vs.length b) :
    run vs a = run vs b := by
  induction vs generalizing a b with
  | nil => exact (runNil a).trans (runNil b).symm
  | cons v vs ih =>
    have head : count a = count b := congrArg (fun xs : List Nat => xs.headD 0) same
    have tail : counts vs.length (shift a) = counts vs.length (shift b) := congrArg List.tail same
    rw [factor v vs a,factor v vs b,head,ih (shift a) (shift b) tail]

private instance : Mul Word := ⟨Word.mul⟩
private instance : HPow Word Nat Word := ⟨Word.pow⟩

private theorem normal (t n m a v w z : Nat) :
    ((n*(a*v)^2*(t*m)^3)^2) * ((z^2*w*(t*n)^3)*(w*n)^3) =
      a^2 * (((a*n)^2*v*(t*m)^3)*(v*m)^3) * ((z*w^2*(t*n)^3)^2) := by
  let A := Word.atom
  let l : Word := (A 1*(A 3*A 4)^2*(A 0*A 2)^3)^2 *
    ((A 6^2*A 5*(A 0*A 1)^3)*(A 5*A 1)^3)
  let r : Word := A 3^2*(((A 3*A 1)^2*A 4*(A 0*A 2)^3)*(A 4*A 2)^3) *
    (A 6*A 5^2*(A 0*A 1)^3)^2
  exact certified [t,n,m,a,v,w,z] l r rfl

/-- Cleared natural-number identity for the two actual lifted costs. It
remains an identity when a denominator vanishes. -/
theorem code_identity (U V : List X) (q p : X → Nat) (zero : ∀ x ∈ V, q x=0) :
    let N := sumMass (U++V) q
    let c := cost (U++V) q p
    let c1 := cost (alphabet U) (first N q) (reference U V p)
    let c2 := cost (alphabet U) (second N q) (reference U V p)
    c2.numerator^2 * (c1.denominator * c.denominator^3) =
      2^(2*N) * (c1.numerator * c.numerator^3) * c2.denominator^2 := by
  let N := sumMass (U++V) q
  let M := sumMass (U++V) p
  let B := 2*M + sumMass V p
  have base : sumMass U q = N := by
    change _ = sumMass (U++V) q
    rw [sumAppend,sumZero V q zero,Nat.add_zero]
  have massB : B+sumMass U p = 3*M := by
    change (2*M + sumMass V p)+sumMass U p = _
    rw [Nat.add_assoc,Nat.add_comm (sumMass V p) (sumMass U p),← sumAppend,twoPlus]
  change (cost (alphabet U) (extend N (fun x => 2*q x)) (extend B p)).numerator^2 *
    ((cost (alphabet U) (extend (2*N) q) (extend B p)).denominator * (cost (U++V) q p).denominator^3) =
    2^(2*N) * ((cost (alphabet U) (extend (2*N) q) (extend B p)).numerator * (cost (U++V) q p).numerator^3) *
      (cost (alphabet U) (extend N (fun x => 2*q x)) (extend B p)).denominator^2
  rw [lifted,lifted]
  simp only [cost,productAppend U V q q zero,productAppend U V q p zero]
  change ((N^N*weightProduct U (fun x => 2*q x) (fun x => 2*q x) *
            (B+sumMass U p)^(N+sumMass U (fun x => 2*q x)))^2) *
          ((B^(2*N)*weightProduct U q p*(2*N+sumMass U q)^(2*N+sumMass U q)) *
            (weightProduct U q p * N^N)^3) =
    2^(2*N)*(((2*N)^(2*N)*weightProduct U q q*(B+sumMass U p)^(2*N+sumMass U q))*
            (weightProduct U q q*M^N)^3) *
          ((B^N*weightProduct U (fun x => 2*q x) p *
            (N+sumMass U (fun x => 2*q x))^(N+sumMass U (fun x => 2*q x)))^2)
  rw [massB,mass_rescale,weight_rescale,weight_rescale,product_rescale,base,
      Nat.add_comm N (2*N),twoPlus]
  rw [powMultiple (2*N) N 2,product_power 2 N N,powMultiple 2 N 2,powMultiple B N 2,
      powMultiple (3*M) N 3,product_power 3 M N,powMultiple (3*N) N 3,product_power 3 N N]
  exact normal (3^N) (N^N) (M^N) (2^N) _ _ _

theorem originalMass (U V : List X) (q : X → Nat) (zero : ∀ x ∈ V, q x=0) :
    sumMass U q = sumMass (U++V) q := by rw [sumAppend,sumZero V q zero,Nat.add_zero]

theorem firstMass (U V : List X) (q : X → Nat) (zero : ∀ x ∈ V, q x=0) :
    let N := sumMass (U++V) q
    sumMass (alphabet U) (first N q) = 3*N := by
  change 2*sumMass (U++V) q + sumMass (U.map some) (extend _ q) = _
  rw [mapMass,originalMass U V q zero,twoPlus]

theorem secondMass (U V : List X) (q : X → Nat) (zero : ∀ x ∈ V, q x=0) :
    let N := sumMass (U++V) q
    sumMass (alphabet U) (second N q) = 3*N := by
  change sumMass (U++V) q + sumMass (U.map some) (extend _ (fun i => 2*q i)) = _
  rw [mapMass,mass_rescale,originalMass U V q zero,Nat.add_comm,twoPlus]

theorem referenceMass (U V : List X) (p : X → Nat) :
    sumMass (alphabet U) (reference U V p) = 3*sumMass (U++V) p := by
  change (2*sumMass (U++V) p+sumMass V p)+sumMass (U.map some) (extend _ p) = _
  rw [mapMass,Nat.add_assoc,Nat.add_comm (sumMass V p),← sumAppend,twoPlus]

private theorem costPositive (xs : List X) (q p : X → Nat)
    (n : 0 < sumMass xs q) (m : 0 < sumMass xs p) (support : Supported xs q p) :
    0 < (cost xs q p).numerator ∧ (cost xs q p).finite :=
  ⟨Nat.mul_pos ((product_positive_iff xs q q).mpr (fun _ _ h => h)) (Nat.pow_pos m),
    (cost_finite_iff xs q p n).mpr support⟩

private theorem liftedPositive (U : List X) {a b : Nat} (q p : X → Nat)
    (ha : 0<a) (hb : 0<b) (support : Supported U q p) :
    let c := cost (alphabet U) (extend a q) (extend b p)
    0 < c.numerator ∧ c.finite := by
  dsimp only
  rw [lifted]
  have op := (product_positive_iff U q p).mpr support
  have oq := (product_positive_iff U q q).mpr (fun _ _ h => h)
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) oq)
           (Nat.pow_pos (Nat.lt_of_lt_of_le hb (Nat.le_add_right b _))),
         Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) op)
           (Nat.pow_pos (Nat.lt_of_lt_of_le ha (Nat.le_add_right a _)))⟩

/-- Every ratio in the cleared identity has both coordinates strictly positive
under the stated support and total assumptions. Zero candidate cells are allowed. -/
theorem code_positive (U V : List X) (q p : X → Nat)
    (hn : 0<sumMass (U++V) q) (hm : 0<sumMass (U++V) p) (support : Supported (U++V) q p) :
    let N := sumMass (U++V) q
    let c := cost (U++V) q p
    let c1 := cost (alphabet U) (first N q) (reference U V p)
    let c2 := cost (alphabet U) (second N q) (reference U V p)
    (0<c.numerator ∧ c.finite) ∧ (0<c1.numerator ∧ c1.finite) ∧ (0<c2.numerator ∧ c2.finite) := by
  let N := sumMass (U++V) q
  let M := sumMass (U++V) p
  let B := 2*M+sumMass V p
  have bp : 0<B := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ 1) hm) (Nat.le_add_right _ _)
  have live : Supported U q p := fun i hi => support i (List.mem_append_left _ hi)
  have scaled : Supported U (fun i => 2*q i) p := by
    intro i hi h
    change 0 < 2*q i at h
    cases e : q i with
    | zero => rw [e,Nat.mul_zero] at h; exact False.elim (Nat.lt_irrefl _ h)
    | succ n => exact live i hi (e ▸ Nat.zero_lt_succ _)
  exact ⟨costPositive (U++V) q p hn hm support,
    liftedPositive U q p (Nat.mul_pos (Nat.zero_lt_succ 1) hn) bp live,
    liftedPositive U _ p hn bp scaled⟩

end Edition.MixedLift
#print axioms Edition.MixedLift.code_identity
#print axioms Edition.MixedLift.code_positive
#print axioms Edition.MixedLift.firstMass
#print axioms Edition.MixedLift.secondMass
#print axioms Edition.MixedLift.referenceMass
