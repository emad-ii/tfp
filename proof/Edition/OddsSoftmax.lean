import Edition.NatArithmetic
/-! Three-way odds consistency and normalized integer softmax, before any cost. -/

namespace Edition.OddsSoftmax

private theorem swapRight (a b c : Nat) : (a*b)*c = (a*c)*b :=
  (Edition.Arithmetic.mul_assoc a b c).trans ((congrArg (fun z => a*z) (Nat.mul_comm b c)).trans
    (Edition.Arithmetic.mul_assoc a c b).symm)

private theorem regroup (a b c d : Nat) :
    (a * (b * c)) * d = (a * c) * (b * d) :=
  (congrArg (fun z => z*d) ((Edition.Arithmetic.mul_assoc a b c).symm.trans (swapRight a b c))).trans
    (Edition.Arithmetic.mul_assoc (a*c) b d)

private theorem swapMiddle (a b c d : Nat) :
    (a*b)*(c*d) = (a*c)*(b*d) :=
  (Edition.Arithmetic.mul_assoc (a*b) c d).symm.trans
    ((congrArg (fun z => z*d) (swapRight a b c)).trans (Edition.Arithmetic.mul_assoc (a*c) b d))

/-- Three observed corrected odds suffice. The positive product is a live
denominator, not an extra regularity condition on the response. -/
theorem three_odds (p₀ p₁ p₂ q₀ q₁ q₂ a b c : Nat)
    (live : 0 < q₂ * p₀ * p₁)
    (ab : q₀ * p₁ = a * (q₁ * p₀))
    (bc : q₁ * p₂ = b * (q₂ * p₁))
    (ac : q₀ * p₂ = c * (q₂ * p₀)) :
    c = a * b := by
  apply Nat.eq_of_mul_eq_mul_right live
  calc
    c * (q₂ * p₀ * p₁) = (c * (q₂ * p₀)) * p₁ := (Edition.Arithmetic.mul_assoc c (q₂*p₀) p₁).symm
    _ = (q₀ * p₂) * p₁ := congrArg (fun z => z*p₁) ac.symm
    _ = (q₀ * p₁) * p₂ := swapRight _ _ _
    _ = (a * (q₁ * p₀)) * p₂ := congrArg (fun z => z*p₂) ab
    _ = (a * p₀) * (q₁ * p₂) := regroup a q₁ p₀ p₂
    _ = (a * p₀) * (b * (q₂ * p₁)) := congrArg (fun z => (a*p₀)*z) bc
    _ = (a * b) * (p₀ * (q₂ * p₁)) := swapMiddle _ _ _ _
    _ = (a * b) * (q₂ * p₀ * p₁) :=
      congrArg (fun z => (a*b)*z) ((Edition.Arithmetic.mul_assoc p₀ q₂ p₁).symm.trans
        (congrArg (fun z => z*p₁) (Nat.mul_comm p₀ q₂)))

/-- One bit of declared evidence doubles prior-corrected odds. Existence of
a live three-way comparison is required for each split of the mark. -/
theorem odds_forced (f : Nat → Nat) (neutral : f 0 = 1) (bit : f 1 = 2)
    (test : ∀ n, ∃ p₀ p₁ p₂ q₀ q₁ q₂ : Nat,
      0 < q₂ * p₀ * p₁ ∧
      q₀ * p₁ = f n * (q₁ * p₀) ∧
      q₁ * p₂ = f 1 * (q₂ * p₁) ∧
      q₀ * p₂ = f (n+1) * (q₂ * p₀))
    (n : Nat) : f n = 2^n := by
  induction n with
  | zero => exact neutral
  | succ n ih =>
    obtain ⟨p₀,p₁,p₂,q₀,q₁,q₂,live,ab,bc,ac⟩ := test n
    calc
      f (n+1) = f n * f 1 := three_odds p₀ p₁ p₂ q₀ q₁ q₂ _ _ _ live ab bc ac
      _ = 2^n * f 1 := congrArg (fun z => z * f 1) ih
      _ = 2^(n+1) := congrArg (fun z => 2^n * z) bit

def sumCounts {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => f x + sumCounts f xs

theorem sumScale {X : Type} (f : X → Nat) (c : Nat) (xs : List X)
    (g : X → Nat) (weigh : ∀ i ∈ xs, f i * c = g i) :
    sumCounts f xs * c = sumCounts g xs := by
  induction xs with
  | nil => exact Nat.zero_mul c
  | cons x xs ih =>
    have head := weigh x (List.Mem.head xs)
    have tail := ih (fun i hi => weigh i (List.Mem.tail x hi))
    calc
      (f x + sumCounts f xs) * c = c * (f x + sumCounts f xs) := Nat.mul_comm _ _
      _ = c * f x + c * sumCounts f xs := Nat.mul_add _ _ _
      _ = f x * c + sumCounts f xs * c :=
        (congrArg (fun z => z + c * sumCounts f xs) (Nat.mul_comm c (f x))).trans
          (congrArg (fun z => f x*c+z) (Nat.mul_comm c (sumCounts f xs)))
      _ = g x + sumCounts f xs * c := congrArg (fun z => z + sumCounts f xs * c) head
      _ = g x + sumCounts g xs := congrArg (fun z => g x + z) tail

/-- One covered reference mark is enough to recover the whole finite law.
Cross multiplication states equality of the normalized readings on live totals. -/
theorem normalized_odds {X : Type} (xs : List X) (p q level : X → Nat)
    (pRef qRef : Nat) (live : 0 < pRef)
    (comparison : ∀ i ∈ xs, q i * pRef = qRef * (p i * 2^(level i))) :
    let w := fun i => p i * 2^(level i)
    ∀ i ∈ xs, q i * sumCounts w xs = w i * sumCounts q xs := by
  let w := fun i => p i * 2^(level i)
  have sq : sumCounts q xs * pRef = qRef * sumCounts w xs :=
    (sumScale q pRef xs _ comparison).trans
      ((sumScale w qRef xs _ (fun i _ => Nat.mul_comm _ _)).symm.trans (Nat.mul_comm _ _))
  change ∀ i ∈ xs, q i * sumCounts w xs = w i * sumCounts q xs
  intro i hi
  apply Nat.eq_of_mul_eq_mul_right live
  calc
    (q i * sumCounts w xs) * pRef = (q i * pRef) * sumCounts w xs := swapRight _ _ _
    _ = (qRef * w i) * sumCounts w xs := congrArg (fun z => z * sumCounts w xs) (comparison i hi)
    _ = w i * (qRef * sumCounts w xs) :=
      (congrArg (fun z => z * sumCounts w xs) (Nat.mul_comm qRef (w i))).trans
        (Edition.Arithmetic.mul_assoc _ _ _)
    _ = w i * (sumCounts q xs * pRef) := congrArg (fun z => w i * z) sq.symm
    _ = (w i * sumCounts q xs) * pRef := (Edition.Arithmetic.mul_assoc _ _ _).symm

theorem binary_calibration_not_enough : (2:Nat)^((1+1)^3) ≠ 2^(1^3)*2^(1^3) := by decide

end Edition.OddsSoftmax

#print axioms Edition.OddsSoftmax.three_odds
#print axioms Edition.OddsSoftmax.odds_forced
#print axioms Edition.OddsSoftmax.normalized_odds
#print axioms Edition.OddsSoftmax.binary_calibration_not_enough
