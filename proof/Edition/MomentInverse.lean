import Edition.Constraints
import Edition.Order
import Edition.ScalarDetermination
import Edition.OrderBasis
set_option genInjectivity false

namespace Edition.MomentInverse
open Edition.Probability
open Edition.Constraints (Geometry)
universe u v w
variable {S : Type u} {K : Type v} {G : Grid S}
variable (C : MarkedOrder G) (R : Geometry K) (f : S → K) (target : K)

/-- The multiplier cut records strict-below moment comparisons on marks.
No sign decision at a single mark is ever used. -/
def thresholdCut (lo : R.lt (f G.bottom) target)
    (mono : ∀ {a b}, C.le a b → R.le (f a) (f b))
    (strictMarks : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
      n*(e+1) < m*(d+1) → R.lt (f (G.mark d n)) (f (G.mark e m)))
    (cotrans : ∀ {a b}, R.lt a b → ∀ x, R.lt a x ∨ R.lt x b) : LocatedUnitCut where
  mem d n := n ≤ d+1 ∧ R.lt (f (G.mark d n)) target
  atZero := ⟨Nat.zero_le _, (G.first 0).symm ▸ lo⟩
  bounded h := h.1
  lower d n e m hn hle hm := by
    have wide := mono ((C.markedOrder d n e m hn hm.1).2 hle)
    refine ⟨hn,?_⟩
    cases cotrans hm.2 (f (G.mark d n)) with
    | inl h => exact False.elim (R.incompatible h wide)
    | inr h => exact h
  located d n e m hn hm hgap := by
    cases cotrans (strictMarks d n e m hn hm hgap) target with
    | inl h => exact Or.inl ⟨hn,h⟩
    | inr h => exact Or.inr (fun mm => R.incompatible h (R.weak mm.2))

/-- Realize the threshold cut on the same parameter interval. The two local
probe facts are direct one-sided consequences of continuity and the
strict endpoint bracket. They do not assert a solution exists. -/
theorem inverse_from_threshold
    (lo : R.lt (f G.bottom) target)
    (mono : ∀ {a b}, C.le a b → R.le (f a) (f b))
    (strictMarks : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
      n*(e+1) < m*(d+1) → R.lt (f (G.mark d n)) (f (G.mark e m)))
    (cotrans : ∀ {a b}, R.lt a b → ∀ x, R.lt a x ∨ R.lt x b)
    (strict : ∀ {a b}, C.lt a b → R.lt (f a) (f b))
    (extendBelow : ∀ x, R.lt (f x) target →
      ∃ d n, n ≤ d+1 ∧ C.lt x (G.mark d n) ∧ R.lt (f (G.mark d n)) target)
    (extendAbove : ∀ x, R.lt target (f x) →
      ∃ d n, n ≤ d+1 ∧ C.lt (G.mark d n) x ∧ R.lt target (f (G.mark d n)))
    (realize : ∃ x, MarkLUB C (thresholdCut C R f target lo mono strictMarks cotrans) x) :
    ∃ x, f x = target ∧ ∀ y, f y = target → y = x := by
  obtain ⟨x, lub⟩ := realize
  have meets : f x = target := by
    apply R.tight
    · intro below
      obtain ⟨d,n,valid,toMark,markBelow⟩ := extendBelow x below
      have upper := (lub x).1 (C.refl x) d n ⟨valid,markBelow⟩
      exact C.incompatible toMark upper
    · intro above
      obtain ⟨d,n,_valid,toX,markAbove⟩ := extendAbove x above
      have upper : C.le x (G.mark d n) := (lub _).2 (by
        intro e m mem
        apply C.closedOrder
        intro strictOpp
        have bad := R.trans markAbove (strict strictOpp)
        exact R.incompatible bad (R.weak mem.2))
      exact C.incompatible toX upper
  refine ⟨x, meets,fun y hy => C.antisymm (C.closedOrder ?_) (C.closedOrder ?_)⟩
  · intro ahead
    have conflict := strict ahead
    rw [meets, hy] at conflict
    exact R.irrefl _ conflict
  · intro behind
    have conflict := strict behind
    rw [meets, hy] at conflict
    exact R.irrefl _ conflict

def HasUpperIntervalBasis (N : Neighborhoods S) : Prop :=
  ∀ x U, N.near x U → U G.top ∨ ∃ b, C.lt x b ∧
    ∀ y, C.le x y → C.lt y b → U y

/-- Continuous inverse specialized to the inherited interval topology.
The LUB premise is for all *located* cuts on this same interval; there is
no postulated inverse, sequence of chosen probes or globally chosen sign. -/
theorem inverse_from_continuity
    (lo : R.lt (f G.bottom) target) (hi : R.lt target (f G.top))
    (mono : ∀ {a b}, C.le a b → R.le (f a) (f b))
    (strict : ∀ {a b}, C.lt a b → R.lt (f a) (f b))
    (markedStrict : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
      n*(e+1) < m*(d+1) → C.lt (G.mark d n) (G.mark e m))
    (cotrans : ∀ {a b}, R.lt a b → ∀ x, R.lt a x ∨ R.lt x b)
    (N : Neighborhoods S) (M : Neighborhoods K)
    (lb : HasLowerIntervalBasis C N) (ub : HasUpperIntervalBasis C N)
    (lowerOpen : ∀ {x a}, R.lt x a → M.near x (fun t => R.lt t a))
    (upperOpen : ∀ {x a}, R.lt a x → M.near x (fun t => R.lt a t))
    (continuous : Continuous N M f)
    (locatedComplete : ∀ cut : LocatedUnitCut, ∃ x, MarkLUB C cut x) :
    ∃ x, f x = target ∧ ∀ y, f y = target → y = x := by
  have strictMarks (d n e m : Nat) (hn : n ≤ d+1) (hm : m ≤ e+1)
      (sep : n*(e+1) < m*(d+1)) : R.lt (f (G.mark d n)) (f (G.mark e m)) :=
    strict (markedStrict d n e m hn hm sep)
  refine inverse_from_threshold C R f target lo mono strictMarks cotrans strict ?_ ?_
    (locatedComplete _)
  · intro x below
    have near := continuous x _ (lowerOpen below)
    cases ub x _ near with
    | inl bad => exact False.elim (R.incompatible bad (R.weak hi))
    | inr window =>
      obtain ⟨b,xb,contains⟩ := window
      obtain ⟨d,n,valid,above,below_b⟩ := C.between xb
      exact ⟨d,n,valid,above,contains _ (C.weak above) below_b⟩
  · intro x above
    have near := continuous x _ (upperOpen above)
    cases lb x _ near with
    | inl bad => exact False.elim (R.incompatible bad (R.weak lo))
    | inr window =>
      obtain ⟨a,ax,contains⟩ := window
      obtain ⟨d,n,valid,above_a,below⟩ := C.between ax
      exact ⟨d,n,valid,below,contains _ above_a (C.weak below)⟩

/-- The exact root of the moment along a normalized family supplies the
minimizer of the *same* divergence to the retained prior. Pythagorean
cancellation must be proved for that divergence, not used to define it. -/
theorem minimum_from_exact_moment {A : Type w}
    (law : S → A) (mean : A → K) (div : A → A → K) (prior : A)
    (root : ∃ x, mean (law x) = target)
    (identity : ∀ t q, mean q = target → mean (law t) = target →
      div q prior = R.add (div q (law t)) (div (law t) prior))
    (nonnegative : ∀ q t, R.le R.zero (div q (law t))) :
    ∃ t, mean (law t) = target ∧
      Edition.Order.Best R.le (fun q => mean q = target) (fun q => div q prior) (law t) := by
  obtain ⟨t, ht⟩ := root
  refine ⟨t, ht, ht, fun q hq => ?_⟩
  change R.le (div (law t) prior) (div q prior)
  rw [identity t q hq ht]
  have bound := R.add_mono (nonnegative q t) (R.le_refl (div (law t) prior))
  rw [R.zero_add] at bound
  exact bound

theorem report_from_exact_moment {A : Type w}
    (law : S → A) (mean : A → K) (div : A → A → K) (prior : A)
    (same : A → A → Prop)
    (identity : ∀ t q, mean q = target → mean (law t) = target →
      div q prior = R.add (div q (law t)) (div (law t) prior))
    (nonnegative : ∀ q t, R.le R.zero (div q (law t)))
    (zero_iff : ∀ q t, div q (law t) = R.zero ↔ same q (law t))
    {t : S} (ht : mean (law t) = target) (q : A) :
    Edition.Order.Best R.le (fun p => mean p = target) (fun p => div p prior) q ↔
      mean q = target ∧ same q (law t) := by
  constructor
  · intro ⟨hq, min⟩
    have step := min (law t) ht
    change R.le (div q prior) (div (law t) prior) at step
    rw [identity t q hq ht] at step
    have added : R.le (R.add (div q (law t)) (div (law t) prior))
        (R.add R.zero (div (law t) prior)) := by
      rw [R.zero_add]
      exact step
    have zeroBound := R.cancel_right_le added
    refine ⟨hq,(zero_iff q t).1 ?_⟩
    exact R.tight (fun h => R.incompatible h (nonnegative q t))
      (fun h => R.incompatible h zeroBound)
  · intro ⟨hq, eq⟩
    refine ⟨hq, fun p hp => ?_⟩
    change R.le (div q prior) (div p prior)
    rw [identity t q hq ht, (zero_iff q t).2 eq, R.zero_add, identity t p hp ht]
    have bound := R.add_mono (nonnegative p t) (R.le_refl (div (law t) prior))
    rw [R.zero_add] at bound
    exact bound

/-- Actual composed endpoint: the real parameter is located from the
normalized moment, then consumed to recover the entire minimum report for
the original divergence. -/
theorem one_moment_determination {A : Type w}
    (law : S → A) (mean : A → K) (div : A → A → K) (prior : A)
    (same : A → A → Prop)
    (lo : R.lt (mean (law G.bottom)) target) (hi : R.lt target (mean (law G.top)))
    (mono : ∀ {a b}, C.le a b → R.le (mean (law a)) (mean (law b)))
    (strict : ∀ {a b}, C.lt a b → R.lt (mean (law a)) (mean (law b)))
    (markedStrict : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
      n*(e+1) < m*(d+1) → C.lt (G.mark d n) (G.mark e m))
    (cotrans : ∀ {a b}, R.lt a b → ∀ x, R.lt a x ∨ R.lt x b)
    (N : Neighborhoods S) (M : Neighborhoods K)
    (lb : HasLowerIntervalBasis C N) (ub : HasUpperIntervalBasis C N)
    (lowerOpen : ∀ {x a}, R.lt x a → M.near x (fun t => R.lt t a))
    (upperOpen : ∀ {x a}, R.lt a x → M.near x (fun t => R.lt a t))
    (continuous : Continuous N M (fun a => mean (law a)))
    (locatedComplete : ∀ cut : LocatedUnitCut, ∃ x, MarkLUB C cut x)
    (identity : ∀ t q, mean q = target → mean (law t) = target →
      div q prior = R.add (div q (law t)) (div (law t) prior))
    (nonnegative : ∀ q t, R.le R.zero (div q (law t)))
    (zero_iff : ∀ q t, div q (law t) = R.zero ↔ same q (law t)) :
    ∃ t, mean (law t) = target ∧ (∀ u, mean (law u) = target → u = t) ∧
      ∀ q, Edition.Order.Best R.le (fun p => mean p = target) (fun p => div p prior) q ↔
        mean q = target ∧ same q (law t) := by
  obtain ⟨t, ht, unique⟩ :=
    inverse_from_continuity C R (fun a => mean (law a)) target lo hi mono strict
      markedStrict cotrans N M lb ub lowerOpen upperOpen continuous locatedComplete
  exact ⟨t,ht,unique,report_from_exact_moment R target law mean div prior same
    identity nonnegative zero_iff ht⟩

end Edition.MomentInverse
#print axioms Edition.MomentInverse.thresholdCut
#print axioms Edition.MomentInverse.inverse_from_threshold
#print axioms Edition.MomentInverse.inverse_from_continuity
#print axioms Edition.MomentInverse.minimum_from_exact_moment
#print axioms Edition.MomentInverse.report_from_exact_moment
#print axioms Edition.MomentInverse.one_moment_determination
