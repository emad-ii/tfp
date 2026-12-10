import Init

/- Zero-axiom finite calculus once ordered scalar and atom analytic lemmas
   have been proved for the upstream real carrier. -/
namespace AbstractGibbs
universe u v

class Scalar (R : Type u) extends Add R, Zero R, Neg R, Mul R, One R, LE R where
  addAssoc : ∀ a b c : R, (a+b)+c = a+(b+c)
  addComm : ∀ a b : R, a+b=b+a
  zeroAdd : ∀ a : R, 0+a=a
  zeroMul : ∀ a : R, 0*a=0
  rightDistribute : ∀ a b c : R, (a+b)*c=a*c+b*c
  addInverse : ∀ a : R, a + -a = 0
  oneMul : ∀ a : R, 1*a=a
  zeroNonneg : (0:R) ≤ 0
  addNonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a+b
  sumVanishing : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → a+b=0 → a=0 ∧ b=0
  gapOrder : ∀ a b : R, 0 ≤ b + -a ↔ a ≤ b
  gapZero : ∀ a b : R, b + -a = 0 ↔ a=b

variable {R : Type u} [Scalar R] {X : Type v}

def sum (xs : List X) (f : X → R) : R :=
  match xs with
  | [] => 0
  | x::ys => f x + sum ys f

theorem sumCongr (xs : List X) (f g : X → R) (h : ∀ x, x ∈ xs → f x = g x) :
    sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sum xs f = g x + sum xs g
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem shuffle (a b c d : R) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Scalar.addAssoc a b _, ← Scalar.addAssoc b c d, Scalar.addComm b c,
    Scalar.addAssoc c b d, ← Scalar.addAssoc a c _]

theorem sumAdd (xs : List X) (f g : X → R) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => exact (Scalar.zeroAdd _).symm
  | cons x xs ih =>
    change (f x + g x)+sum xs (fun i => f i+g i) = _
    rw [ih]
    exact shuffle _ _ _ _

theorem sumMul (xs : List X) (f : X → R) (c : R) :
    sum xs (fun i => f i*c)=sum xs f*c := by
  induction xs with
  | nil => exact (Scalar.zeroMul _).symm
  | cons x xs ih =>
    change f x*c+sum xs (fun i => f i*c) = _
    rw [ih]
    exact (Scalar.rightDistribute _ _ _).symm

theorem sumZero (xs : List X) : sum xs (fun _ => (0:R))=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (Scalar.zeroAdd _).trans ih

theorem sumNeg (xs : List X) (f : X → R) :
    sum xs (fun i => -f i)= -(sum xs f) := by
  have h : sum xs (fun i => f i + -f i) = 0 :=
    (sumCongr _ _ _ (fun i _ => Scalar.addInverse (f i))).trans (sumZero _)
  rw [sumAdd] at h
  have hh : sum xs (fun i => -f i) + sum xs f = 0 :=
    (Scalar.addComm _ _).trans h
  calc
    sum xs (fun i => -f i) = (sum xs (fun i => -f i)) + 0 :=
      (Scalar.addComm _ _).trans (Scalar.zeroAdd _) |>.symm
    _ = (sum xs (fun i => -f i)) + (sum xs f + -(sum xs f)) :=
      congrArg (fun t => sum xs (fun i => -f i)+t) (Scalar.addInverse _).symm
    _ = _ := by rw [← Scalar.addAssoc, hh, Scalar.zeroAdd]

theorem nonnegSum (xs : List X) (f : X → R) (h : ∀ i, i ∈ xs → 0 ≤ f i) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => exact Scalar.zeroNonneg
  | cons x xs ih => exact Scalar.addNonneg (h x (.head _)) (ih (fun i hi => h i (.tail _ hi)))

theorem zeroSum_iff (xs : List X) (f : X → R) (h : ∀ i, i ∈ xs → 0 ≤ f i) :
    sum xs f = 0 ↔ ∀ i, i ∈ xs → f i = 0 := by
  refine ⟨?_,fun hs => (sumCongr _ _ _ hs).trans (sumZero _)⟩
  induction xs with
  | nil => intro _ i hi; cases hi
  | cons x tail ih =>
    intro hv i hi
    have ht : ∀ j, j ∈ tail → 0 ≤ f j := fun j hj => h j (.tail _ hj)
    have e := Scalar.sumVanishing (h x (.head _)) (nonnegSum tail f ht) hv
    cases hi with
    | head => exact e.1
    | tail _ hm => exact ih ht e.2 i hm

def cost (xs : List X) (divLog : R → R → R) (q p : X → R) : R :=
  sum xs (fun i => q i * divLog (q i) (p i))

def payoff (xs : List X) (q value : X → R) : R := sum xs (fun i => q i * value i)

/-- These local conditions are the atomwise log-density identity and the
one-variable strict supporting-line inequality. The output is an exact
characterization of the full finite menu of optimizing laws. -/
theorem composedOptimum (xs : List X) (divLog : R → R → R)
    (p q t value : X → R) (logZ : R)
    (qn : sum xs q = 1) (tn : sum xs t = 1)
    (refChange : ∀ i, i ∈ xs →
      q i * divLog (q i) (t i) =
        (q i * divLog (q i) (p i) + -(q i * value i)) + q i * logZ)
    (positiveGap : ∀ i, i ∈ xs → 0 ≤ ((q i * divLog (q i) (t i) + -q i) + t i))
    (strictGap : ∀ i, i ∈ xs → (((q i * divLog (q i) (t i) + -q i) + t i) = 0 ↔ q i = t i)) :
    let objective := payoff xs q value + -(cost xs divLog q p)
    (objective ≤ logZ) ∧ (objective = logZ ↔ ∀ i, i ∈ xs → q i = t i) := by
  have loss : cost xs divLog q t = logZ + -(payoff xs q value + -(cost xs divLog q p)) := by
    calc
      _ = sum xs (fun i => (q i * divLog (q i) (p i) + -(q i*value i)) + q i*logZ) :=
        sumCongr _ _ _ refChange
      _ = (cost xs divLog q p + -(payoff xs q value)) + logZ := by
        unfold cost payoff
        rw [sumAdd, sumAdd, sumMul, sumNeg, qn, Scalar.oneMul]
      _ = _ := by
        have negNeg (x : R) : -(-x)=x :=
          ((Scalar.gapZero x (-(-x))).mp ((Scalar.addComm _ _).trans (Scalar.addInverse (-x)))).symm
        have invAdd (a b : R) : -(a+b) = -a + -b := by
          apply (Scalar.gapZero (-(a+b)) (-a + -b)).mp
          rw [negNeg, shuffle, Scalar.addComm (-a) a, Scalar.addComm (-b) b,
            Scalar.addInverse, Scalar.addInverse, Scalar.zeroAdd]
        rw [invAdd, negNeg, Scalar.addComm (-(payoff xs q value)), Scalar.addComm _ logZ]
  let g := fun i => (q i * divLog (q i) (t i) + -q i) + t i
  have sumEq : sum xs g = cost xs divLog q t := by
    change sum xs (fun i => (q i * divLog (q i) (t i) + -q i) + t i) =
      sum xs (fun i => q i * divLog (q i) (t i))
    rw [sumAdd, sumAdd, sumNeg, qn, tn, Scalar.addAssoc,
      Scalar.addComm (-(1:R)) 1, Scalar.addInverse, Scalar.addComm _ 0, Scalar.zeroAdd]
  have good := nonnegSum xs g positiveGap
  have zero := zeroSum_iff xs g positiveGap
  rw [sumEq, loss] at good zero
  refine ⟨(Scalar.gapOrder _ _).mp good, ?_⟩
  exact ((Scalar.gapZero _ _).symm.trans zero).trans
    ⟨fun h i hi => (strictGap i hi).mp (h i hi),fun h i hi => (strictGap i hi).mpr (h i hi)⟩

end AbstractGibbs
#print axioms AbstractGibbs.composedOptimum
