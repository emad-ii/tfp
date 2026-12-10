import Edition.MomentInverse
import Edition.FiniteKLCancellation
set_option genInjectivity false

namespace Edition.FiniteMomentCascade
open Edition.Probability
open Edition.Constraints (Geometry Simplex)
open Edition.FiniteKLCancellation (mean score same_moment_pythagorean)
open Edition.MomentInverse (HasUpperIntervalBasis one_moment_determination)
universe u v w

structure Law {X : Type u} {K : Type v} (R : Geometry K) (xs : List X) where
  mass : X → K
  isLaw : Simplex R xs mass

variable {S : Type u} {K : Type v} {X : Type w} {G : Grid S}
variable (C : MarkedOrder G) (R : Geometry K)
variable (xs : List X) (feat : X → K) (chi negLog : K → K)

def moment (q : Law R xs) : K := mean R xs feat q.mass

def cost (q r : Law R xs) : K := score R xs chi negLog q.mass r.mass

def sameLaw (q r : Law R xs) : Prop := ∀ i, i ∈ xs → q.mass i = r.mass i

/-- This joins normalized finite readout, coordinate negative-log law,
real separated threshold inversion, the algebraic Pythagorean identity and
entire optimum report for the retained prior and feature. The analytic
monotonicity and Gibbs scalar inequalities remain named inputs. -/
theorem finite_one_moment_determination (prior : Law R xs) (law : S → Law R xs)
    (target : K) (coefficient offset : S → K)
    (lo : R.lt (moment R xs feat (law G.bottom)) target)
    (hi : R.lt target (moment R xs feat (law G.top)))
    (mono : ∀ {a b}, C.le a b →
      R.le (moment R xs feat (law a)) (moment R xs feat (law b)))
    (strict : ∀ {a b}, C.lt a b →
      R.lt (moment R xs feat (law a)) (moment R xs feat (law b)))
    (markedStrict : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
      n*(e+1) < m*(d+1) → C.lt (G.mark d n) (G.mark e m))
    (cotrans : ∀ {a b}, R.lt a b → ∀ x, R.lt a x ∨ R.lt x b)
    (N : Neighborhoods S) (M : Neighborhoods K)
    (lb : HasLowerIntervalBasis C N) (ub : HasUpperIntervalBasis C N)
    (lowerOpen : ∀ {x a}, R.lt x a → M.near x (fun t => R.lt t a))
    (upperOpen : ∀ {x a}, R.lt a x → M.near x (fun t => R.lt a t))
    (continuous : Continuous N M (fun a => moment R xs feat (law a)))
    (locatedComplete : ∀ cut : LocatedUnitCut, ∃ x, MarkLUB C cut x)
    (affine : ∀ t i, i ∈ xs → negLog (prior.mass i) =
      R.add (negLog ((law t).mass i)) (R.add (R.mul (coefficient t) (feat i)) (offset t)))
    (diag : ∀ t i, i ∈ xs → R.add (chi ((law t).mass i))
      (R.mul ((law t).mass i) (negLog ((law t).mass i))) = R.zero)
    (nonnegative : ∀ q t, R.le R.zero (cost R xs chi negLog q (law t)))
    (zero_iff : ∀ q t, cost R xs chi negLog q (law t) = R.zero ↔ sameLaw R xs q (law t)) :
    ∃ t, moment R xs feat (law t) = target ∧
      (∀ u, moment R xs feat (law u) = target → u = t) ∧
      ∀ q, Edition.Order.Best R.le (fun p => moment R xs feat p = target)
        (fun p => cost R xs chi negLog p prior) q ↔
        moment R xs feat q = target ∧ sameLaw R xs q (law t) := by
  refine one_moment_determination C R target law (moment R xs feat)
    (cost R xs chi negLog) prior (sameLaw R xs) lo hi mono strict markedStrict cotrans
    N M lb ub lowerOpen upperOpen continuous locatedComplete ?_ nonnegative zero_iff
  intro t q hq ht
  exact same_moment_pythagorean R xs chi negLog feat q.mass prior.mass (law t).mass
    (coefficient t) (offset t) (affine t) q.isLaw.2 (law t).isLaw.2 (hq.trans ht.symm)
    (diag t)

end Edition.FiniteMomentCascade
#print axioms Edition.FiniteMomentCascade.finite_one_moment_determination
