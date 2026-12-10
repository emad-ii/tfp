import Edition.Accounting
import Edition.RationalKL

namespace Edition.AccountingCode
open Edition.Accounting Edition.Optimization Edition.PointScore

/-- The fold used to validate a normalized histogram is the executable score
routine's sum of counts, for the identical input list. -/
theorem sum_agrees {X : Type} (xs : List X) (q : X → Nat) : sumMass xs q = sumN xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (q x + ·) ih

/-- Numerator and denominator identities separately, including every zero row. -/
theorem product_components {X : Type} [DecidableEq X] (F : Alphabet X)
    (q p : Hist X) (hp : Valid F p) (hs : Dom q p) (xs : List X) :
    let k := massProduct xs q (observedMass F q p hp hs)
    k.num = weightProduct xs q.num p.num ∧ k.den = p.den ^ sumMass xs q.num := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    let a := observedMass F q p hp hs x
    let b := massProduct xs q (observedMass F q p hp hs)
    have step : (a.pow (q.num x)).num = p.num x ^ q.num x ∧
        (a.pow (q.num x)).den = p.den ^ q.num x := by
      by_cases hi : 0 < q.num x
      · have live : a = coordinate F p hp x (hs x hi) := dite_eq_left hi
        rw [live]
        exact power_components _ _
      · have z := Nat.le_antisymm (Nat.le_of_not_gt hi) (Nat.zero_le _)
        rw [z]
        exact ⟨rfl,rfl⟩
    change (a.pow (q.num x)).num * b.num = p.num x^q.num x * weightProduct xs q.num p.num ∧
      (a.pow (q.num x)).den * b.den = p.den ^ (q.num x + sumMass xs q.num)
    refine ⟨(congrArg (· * b.num) step.1).trans (congrArg (p.num x^q.num x * ·) ih.1),?_⟩
    exact (congrArg (· * b.den) step.2).trans
      ((congrArg (p.den^q.num x * ·) ih.2).trans (Optimization.power_add _ _ _).symm)

/-- The products of normalized masses and the integer code agree in the same
orientation, with no cancellation of positive factors needed. -/
theorem code_components {X : Type} [DecidableEq X] (F : Alphabet X)
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) :
    let u := massProduct F.atoms q (observedMass F q q hq (fun _ h => h))
    let v := massProduct F.atoms q (observedMass F q p hp hs)
    let code := cost F.atoms q.num p.num
    u.num*v.den = code.numerator ∧ v.num*u.den = code.denominator := by
  intro u v code
  have uq := product_components F q q hq (fun _ h => h) F.atoms
  have vp := product_components F q p hp hs F.atoms
  have qden := (sum_agrees F.atoms q.num).trans hq.2
  have pden := (sum_agrees F.atoms p.num).trans hp.2
  change u.num*v.den = weightProduct F.atoms q.num q.num * (sumMass F.atoms p.num)^_ ∧
    v.num*u.den = weightProduct F.atoms q.num p.num * (sumMass F.atoms q.num)^_
  rw [uq.1,uq.2,vp.1,vp.2,←qden,←pden]
  exact ⟨rfl,rfl⟩

/-- PointScore's strict comparison and the RationalKL exponentiated code
perform the very same integer test at every rational threshold. -/
theorem cut_iff_code {X : Type} [DecidableEq X] (F : Alphabet X)
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) (m n : Nat) :
    let u := massProduct F.atoms q (observedMass F q q hq (fun _ h => h))
    let v := massProduct F.atoms q (observedMass F q p hp hs)
    let c := cost F.atoms q.num p.num
    (v.pow n).below ((Mass.half.pow m).mul (u.pow n)) ↔ c.denominator^n * 2^m < c.numerator^n := by
  intro u v c
  have co := code_components F q p hq hp hs
  change (v.pow n).num * ((Mass.half.pow m).den*(u.pow n).den) <
      (v.pow n).den * ((Mass.half.pow m).num*(u.pow n).num) ↔ _
  rw [(power_components v n).1,(power_components u n).2,(power_components v n).2,
      (power_components u n).1,(power_components Mass.half m).2,(power_components Mass.half m).1]
  change v.num^n*(2^m*u.den^n) < v.den^n*(1^m*u.num^n) ↔
    c.denominator^n * 2^m < c.numerator^n
  rw [Nat.one_pow,Nat.one_mul,Nat.mul_comm (2^m) (u.den^n),←Arithmetic.mul_assoc,
    ←Optimization.product_power,Nat.mul_comm (v.den^n) (u.num^n),←Optimization.product_power,co.1,co.2]

theorem transition_code_cut {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (lt : G → G → Prop) (irrefl : ∀ g, ¬ lt g g) (asymm : ∀ {g h}, lt g h → ¬ lt h g)
    (growth : ∀ g d, lt K.zero d → lt g (K.add g d)) (positive : Positive A lt)
    (shift : ∀ a b c, lt a b ↔ lt (K.add a c) (K.add b c))
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) (m n : Nat) :
    let c := cost F.atoms q.num p.num
    lt (K.times m (atomScore A Mass.half)) (K.times n (K.times q.den (A.cost q p))) ↔
      c.denominator^n * 2^m < c.numerator^n :=
  (transition_cut F K A lt irrefl asymm growth positive shift q p hq hp hs m n).trans
    (cut_iff_code F q p hq hp hs m n)

/-- The actual finiteValue stream computed by RationalKL brackets the original
accounting theory's transition at every depth. The divisor is the final total. -/
theorem bracket_accounts {X G : Type} [DecidableEq X] (F : Alphabet X) (K : Additive G) (A : Theory K)
    (lt : G → G → Prop) (irrefl : ∀ g, ¬ lt g g) (asymm : ∀ {g h}, lt g h → ¬ lt h g)
    (growth : ∀ g d, lt K.zero d → lt g (K.add g d)) (positive : Positive A lt)
    (shift : ∀ a b c, lt a b ↔ lt (K.add a c) (K.add b c))
    (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p) (k : Nat) :
    let qtotal := Eq.mp (congrArg (0 < ·) ((sum_agrees F.atoms q.num).trans hq.2).symm) hq.1
    let ptotal := Eq.mp (congrArg (0 < ·) ((sum_agrees F.atoms p.num).trans hp.2).symm) hp.1
    let finite := (cost_finite_iff F.atoms q.num p.num qtotal).mpr (fun i _ h => hs i h)
    let value := RationalKL.finiteValue F.atoms q.num p.num qtotal ptotal finite
    let digit := value.stream.numerator k
    let totalCost := K.times (2^k) (K.times q.den (A.cost q p))
    value.divisor = q.den ∧
      (¬ lt (K.times digit (atomScore A Mass.half)) totalCost) ∧
      ∀ j, digit = j+1 → lt (K.times j (atomScore A Mass.half)) totalCost := by
  intro qtotal ptotal finite value digit totalCost
  have bound := RationalKL.bracket_certificate F.atoms q.num p.num qtotal ptotal finite k
  have compare (m : Nat) := transition_code_cut F K A lt irrefl asymm growth positive shift q p hq hp hs m (2^k)
  exact ⟨(sum_agrees F.atoms q.num).trans hq.2,fun h => Nat.not_lt_of_ge bound.1 ((compare digit).mp h),
    fun j hj => (compare j).mpr (bound.2 j hj)⟩

end Edition.AccountingCode

#print axioms Edition.AccountingCode.product_components
#print axioms Edition.AccountingCode.code_components
#print axioms Edition.AccountingCode.cut_iff_code
#print axioms Edition.AccountingCode.transition_code_cut
#print axioms Edition.AccountingCode.bracket_accounts
