import Edition.Constraints
set_option genInjectivity false

namespace Edition.FiniteKLCancellation
open Edition.Constraints
universe u v
variable {K : Type u} {X : Type v}
variable (G : Geometry K)

private theorem sum_congr (xs : List X) (f g : X → K)
    (same : ∀ i, i ∈ xs → f i = g i) :
    sum G xs f = sum G xs g := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    change G.add (f h) (sum G xs f) = G.add (g h) (sum G xs g)
    rw [same _ (.head _), ih (fun i hi => same i (.tail _ hi))]

private theorem interleave (a b c d : K) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc, ← G.add_assoc]

private theorem sum_add (xs : List X) (f g : X → K) :
    sum G xs (fun i => G.add (f i) (g i)) = G.add (sum G xs f) (sum G xs g) := by
  induction xs with
  | nil => exact (G.zero_add _).symm
  | cons h xs ih =>
    change G.add (G.add (f h) (g h)) (sum G xs (fun i => G.add (f i) (g i))) =
      G.add (G.add (f h) (sum G xs f)) (G.add (g h) (sum G xs g))
    rw [ih, interleave]

private theorem sum_scale (xs : List X) (c : K) (f : X → K) :
    sum G xs (fun i => G.mul c (f i)) = G.mul c (sum G xs f) := by
  induction xs with
  | nil => exact (G.mul_zero _).symm
  | cons h xs ih =>
    change G.add (G.mul c (f h)) (sum G xs (fun i => G.mul c (f i))) =
      G.mul c (G.add (f h) (sum G xs f))
    rw [ih, G.mul_add]

private theorem sum_zero (xs : List X) : sum G xs (fun _ => G.zero) = G.zero := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    change G.add G.zero (sum G xs (fun _ => G.zero)) = G.zero
    rw [G.zero_add, ih]

/-- Finite KL on a positive-reference face. chi is the continuous
zero-safe x log x; negLog is negative log of positive reference weights.
A caller identifies these with the upstream score. -/
def score (xs : List X) (chi negLog : K → K) (q r : X → K) : K :=
  sum G xs (fun i => G.add (chi (q i)) (G.mul (q i) (negLog (r i))))

def mean (xs : List X) (feat q : X → K) : K :=
  sum G xs (fun i => G.mul (q i) (feat i))

theorem affine_shift (xs : List X) (chi negLog : K → K) (feat q prior w : X → K)
    (lambda offset : K)
    (affine : ∀ i, i ∈ xs → negLog (prior i) =
      G.add (negLog (w i)) (G.add (G.mul lambda (feat i)) offset)) :
    score G xs chi negLog q prior = G.add (score G xs chi negLog q w)
      (G.add (G.mul lambda (mean G xs feat q)) (G.mul offset (sum G xs q))) := by
  unfold score mean
  let main := fun i => G.add (chi (q i)) (G.mul (q i) (negLog (w i)))
  let linear := fun i => G.mul lambda (G.mul (q i) (feat i))
  let constant := fun i => G.mul offset (q i)
  have split :
      sum G xs (fun i => G.add (chi (q i)) (G.mul (q i) (negLog (prior i)))) =
      sum G xs (fun i => G.add (main i) (G.add (linear i) (constant i))) := by
    apply sum_congr
    intro i hi
    dsimp only [main,linear,constant]
    rw [affine i hi, G.mul_add, G.mul_add, ← G.add_assoc, ← G.mul_assoc,
      G.mul_comm (q i) lambda, G.mul_assoc, G.mul_comm (q i) offset]
  rw [split, sum_add G xs main (fun i => G.add (linear i) (constant i)), sum_add G xs linear constant]
  dsimp only [linear,constant]
  rw [sum_scale, sum_scale]

theorem same_moment_pythagorean (xs : List X) (chi negLog : K → K)
    (feat q prior w : X → K) (lambda offset : K)
    (affine : ∀ i, i ∈ xs → negLog (prior i) =
      G.add (negLog (w i)) (G.add (G.mul lambda (feat i)) offset))
    (nq : sum G xs q = G.one) (nw : sum G xs w = G.one)
    (matching : mean G xs feat q = mean G xs feat w)
    (diagPoint : ∀ i, i ∈ xs →
      G.add (chi (w i)) (G.mul (w i) (negLog (w i))) = G.zero) :
    score G xs chi negLog q prior =
      G.add (score G xs chi negLog q w) (score G xs chi negLog w prior) := by
  have diag : score G xs chi negLog w w = G.zero :=
    (sum_congr G xs _ (fun _ => G.zero) diagPoint).trans (sum_zero G xs)
  rw [affine_shift G xs chi negLog feat q prior w lambda offset affine,
    affine_shift G xs chi negLog feat w prior w lambda offset affine,
    nq, nw, matching, diag, G.zero_add]

end Edition.FiniteKLCancellation
#print axioms Edition.FiniteKLCancellation.affine_shift
#print axioms Edition.FiniteKLCancellation.same_moment_pythagorean
