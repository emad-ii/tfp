import Edition.Constraints
import Edition.Order

set_option genInjectivity false

namespace Edition.ProjectionRecovery
open Edition.Constraints
universe u v
variable {K : Type u} {X : Type v} {G : Geometry K}

/-- An actual dense set of admissible tests determines all lower bounds
of a continuous cost. No rational attainment or choice of approximants
is needed. -/
theorem lowerBounds_iff {S : ScalarTopology G} {xs : List X}
    {tested feasible : (X → K) → Prop}
    (included : ∀ q, tested q → feasible q)
    (density : ∀ q, feasible q → Adherent S xs tested q)
    {score : (X → K) → K} (continuity : Continuous S xs score) (bound : K) :
    (∀ q, tested q → G.le bound (score q)) ↔
      (∀ q, feasible q → G.le bound (score q)) := by
  constructor
  · intro test q hq
    have const_cont : Continuous S xs (fun _ => bound) :=
      fun _ U h => ⟨fun _ => True, .whole, fun _ _ => S.contains h⟩
    exact comparison_at_adherent S xs const_cont continuity (density q hq) test
  · exact fun h q qtest => h q (included q qtest)

theorem minimumReport_iff {S : ScalarTopology G} {xs : List X}
    {tested feasible : (X → K) → Prop}
    (included : ∀ q, tested q → feasible q)
    (density : ∀ q, feasible q → Adherent S xs tested q)
    {score : (X → K) → K} (continuity : Continuous S xs score) (q : X → K) :
    Edition.Order.Best G.le feasible score q ↔
      feasible q ∧ ∀ p, tested p → G.le (score q) (score p) :=
  ⟨fun h => ⟨h.1, (lowerBounds_iff included density continuity _).2 h.2⟩,
   fun h => ⟨h.1, (lowerBounds_iff included density continuity _).1 h.2⟩⟩

theorem greatestLowerBound_iff {S : ScalarTopology G} {xs : List X}
    {tested feasible : (X → K) → Prop}
    (included : ∀ q, tested q → feasible q)
    (density : ∀ q, feasible q → Adherent S xs tested q)
    {score : (X → K) → K} (continuity : Continuous S xs score) (bound : K) :
    Edition.Order.GLB G.le tested score bound ↔
      Edition.Order.GLB G.le feasible score bound :=
  ⟨fun ⟨lo, greatest⟩ =>
      ⟨(lowerBounds_iff included density continuity _).1 lo,
        fun p h => greatest p ((lowerBounds_iff included density continuity _).2 h)⟩,
   fun ⟨lo, greatest⟩ =>
      ⟨(lowerBounds_iff included density continuity _).2 lo,
        fun p h => greatest p ((lowerBounds_iff included density continuity _).1 h)⟩⟩

/-- At most one attained minimizer on the actual retained coordinates.
Strict midpoint convexity needs only a witnessed strict difference at
one coordinate, never a global decision of equality between laws. -/
theorem attainable_minimum_unique
    (xs : List X) (half : K) (half_norm : G.add half half = G.one)
    {feasible : (X → K) → Prop} {score : (X → K) → K}
    (mid_feasible : ∀ q r, feasible q → feasible r →
      feasible (mix G half half q r))
    (strict_gap : ∀ q r, feasible q → feasible r →
      (∃ i, i ∈ xs ∧ (G.lt (q i) (r i) ∨ G.lt (r i) (q i))) →
      G.lt (score (mix G half half q r)) (G.mul half (G.add (score q) (score r))))
    {q r : X → K}
    (hq : Edition.Order.Best G.le feasible score q)
    (hr : Edition.Order.Best G.le feasible score r) :
    ∀ i, i ∈ xs → q i = r i := by
  have same : score q = score r :=
    G.tight (fun h => G.incompatible h (hr.2 q hq.1))
      (fun h => G.incompatible h (hq.2 r hr.1))
  have no_strict : ¬ ∃ i, i ∈ xs ∧ (G.lt (q i) (r i) ∨ G.lt (r i) (q i)) := by
    intro witness
    have g := strict_gap q r hq.1 hr.1 witness
    rw [← same, G.mul_comm half, G.add_mul, ← G.mul_add, half_norm, G.mul_one] at g
    exact G.incompatible g (hq.2 _ (mid_feasible q r hq.1 hr.1))
  intro i hi
  exact G.tight (fun h => no_strict ⟨i,hi,.inl h⟩) (fun h => no_strict ⟨i,hi,.inr h⟩)

end Edition.ProjectionRecovery
#print axioms Edition.ProjectionRecovery.lowerBounds_iff
#print axioms Edition.ProjectionRecovery.minimumReport_iff
#print axioms Edition.ProjectionRecovery.greatestLowerBound_iff
#print axioms Edition.ProjectionRecovery.attainable_minimum_unique
