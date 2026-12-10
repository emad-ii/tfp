import Edition.HardEvidenceProjection

set_option genInjectivity false
namespace Edition.BoundaryMaxEnt
open Optimization HardEvidenceProjection RealKLExtension
universe u
variable {X : Type u}

/-- A rational expectation bound c/d with d positive. -/
def Budget (L : List X) (K : X → Nat) (c d : Nat) (q : X → Nat) : Prop :=
  0<sumMass L q ∧ d*weightedSum L q K ≤ c*sumMass L q

def leastLevel (K : X → Nat) (m : Nat) (i : X) := decide (K i=m)

private theorem minimum_cost (L : List X) (K q : X → Nat) (m : Nat) (low : ∀ i, i∈L → m≤K i) :
    m*sumMass L q ≤ weightedSum L q K := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    change m*(q i+sumMass xs q) ≤ q i*K i + weightedSum xs q K
    rw [Nat.mul_add,Nat.mul_comm m (q i)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (low i (.head _))) (ih (fun j hj => low j (.tail _ hj)))

private theorem at_minimum (L : List X) (K q : X → Nat) (m : Nat) (low : ∀ i, i∈L → m≤K i) :
    weightedSum L q K ≤ m*sumMass L q ↔ ∀ i, i∈L → leastLevel K m i=false → q i=0 := by
  induction L with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => Nat.le_refl 0⟩
  | cons i xs ih =>
    have lt := fun j hj => low j (.tail _ hj)
    have tailLow := minimum_cost xs K q m lt
    have hLow := Nat.mul_le_mul_left (q i) (low i (.head _))
    change (q i*K i + weightedSum xs q K ≤ m*(q i+sumMass xs q)) ↔ _
    rw [Nat.mul_add,Nat.mul_comm m (q i)]
    constructor
    · intro budget
      have th : weightedSum xs q K ≤ m*sumMass xs q := by
        apply Nat.le_of_not_lt
        intro bad
        exact Nat.not_lt_of_ge budget (Nat.add_lt_add_of_le_of_lt hLow bad)
      have hh : q i*K i ≤ q i*m := by
        apply Nat.le_of_not_lt
        intro bad
        exact Nat.not_lt_of_ge budget (Nat.add_lt_add_of_lt_of_le bad tailLow)
      intro j mem dead
      cases mem with
      | head =>
        cases hj : q i with
        | zero => rfl
        | succ n =>
          have positive : 0<q i := hj ▸ Nat.zero_lt_succ _
          have eq := Nat.le_antisymm (Nat.le_of_mul_le_mul_left hh positive) (low i (.head _))
          exact False.elim (Bool.noConfusion ((decide_eq_true eq).symm.trans dead))
      | tail _ h => exact (ih lt).mp th j h dead
    · intro face
      apply Nat.add_le_add _ ((ih lt).mpr (fun j h => face j (.tail _ h)))
      by_cases eq : K i=m
      · rw [eq]; exact Nat.le_refl _
      · rw [face i (.head _) (decide_eq_false eq)]; rw [Nat.zero_mul,Nat.zero_mul]; exact Nat.le_refl _

theorem minimum_budget_iff (L : List X) (K : X → Nat) (m : Nat) (low : ∀ i, i∈L → m≤K i)
    (q : X → Nat) : Budget L K m 1 q ↔ Face L (leastLevel K m) q := by
  change (0<sumMass L q ∧ 1*weightedSum L q K ≤ m*sumMass L q) ↔ _
  rw [Nat.one_mul]
  exact ⟨fun h => ⟨h.1,(at_minimum L K q m low).mp h.2⟩,
         fun h => ⟨h.1,(at_minimum L K q m low).mpr h.2⟩⟩

theorem impossible_below (L : List X) (K : X → Nat) (m c d : Nat) (low : ∀ i, i∈L → m≤K i)
    (below : c<d*m) : ¬ ∃ q, Budget L K c d q := by
  rintro ⟨q,positive,within⟩
  have small := Nat.mul_lt_mul_of_pos_right below positive
  rw [Arithmetic.mul_assoc] at small
  exact (Nat.not_lt_of_ge within) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left d (minimum_cost L K q m low)))

private theorem transport_max (L : List X) {C D : (X → Nat) → Prop} (test : ∀ q, C q ↔ D q)
    (q : X → Nat) : NormalizedMax L C q ↔ NormalizedMax L D q :=
  ⟨fun h => ⟨(test q).mp h.1,fun r hr => h.2 r ((test r).mpr hr)⟩,
   fun h => ⟨(test q).mpr h.1,fun r hr => h.2 r ((test r).mp hr)⟩⟩

/-- At the minimum achievable complexity the full optimizer report is the
uniform law on precisely the minimizing atoms, on every histogram grid. -/
theorem minimum_complexity (L : List X) (K : X → Nat) (m : Nat) (low : ∀ i, i∈L → m≤K i)
    (attains : ∃ i, i∈L ∧ K i=m) (q : X → Nat) :
    NormalizedMax L (Budget L K m 1) q ↔ sameLaw L q (restrict (leastLevel K m) (fun _ => 1)) := by
  obtain ⟨i,mem,tight⟩ := attains
  have feasibility := (feasible_iff L (leastLevel K m)).mpr ⟨i,mem,decide_eq_true tight⟩
  obtain ⟨candidate,f⟩ := feasibility
  have countPos : 0<eventMass L (leastLevel K m) (fun _ => 1) :=
    (finite_feasible_iff _ _ _).mp ⟨candidate,f,(cost_finite_iff _ _ _ f.1).mpr (fun _ _ _ => Nat.zero_lt_one)⟩
  have len : 0<L.length := by cases L with
                             | nil => exact nomatch mem
                             | cons => exact Nat.zero_lt_succ _
  exact (transport_max L (minimum_budget_iff L K m low) q).trans (counting_maxent_iff L _ q len countPos)

/-- On the upper branch, any predicate permitting the counting law has
that law as a maximum. Ties on arbitrary count grids are exactly its
normalized presentations satisfying the predicate. -/
theorem uniform_feasible (L : List X) (len : 0<L.length) (C : (X → Nat) → Prop)
    (law : ∀ q, C q → 0<sumMass L q) (permits : C (fun _ => 1)) (q : X → Nat) :
    NormalizedMax L C q ↔ C q ∧ sameLaw L q (fun _ => 1) := by
  let E : X → Bool := fun _ => true
  have all (r : X → Nat) : Face L E r ↔ 0<sumMass L r :=
    ⟨fun h => h.1,fun pos => ⟨pos,fun _ _ h => False.elim (Bool.noConfusion h)⟩⟩
  have he : 0<eventMass L E (fun _ => 1) := law _ permits
  constructor
  · intro h
    have costOpt := (normalized_counting_opt_iff L C q law len).mpr h
    have finite (s : X → Nat) (sp : 0<sumMass L s) : (cost L s (fun _ => 1)).finite :=
      (cost_finite_iff _ _ _ sp).mpr (fun _ _ _ => Nat.zero_lt_one)
    have onepos := law _ permits
    have onefin := finite _ onepos
    have qpos := law q h.1
    have qfin := costOpt.2.1
    have q_le_one := (LogOrder.kl_order_iff L q (fun _ => 1) (fun _ => 1) qpos onepos onepos qfin onefin).mpr
      (costOpt.2.2 _ permits onefin)
    have one_le_event := (hits_minimum_iff L E (fun _ => 1) (fun _ => 1) ((all _).mpr onepos) onepos he onefin).mpr
      ⟨onepos,he,fun _ _ => rfl⟩
    exact ⟨h.1,(hits_minimum_iff L E q (fun _ => 1) ((all _).mpr qpos) onepos he qfin).mp
      (fun m n hit => one_le_event m n (q_le_one m n hit))⟩
  · rintro ⟨cq,same⟩
    have whole := (counting_maxent_iff L E q len he).mpr same
    exact ⟨cq,fun r hr => whole.2 r ((all _).mpr (law r hr))⟩

theorem above_uniform_mean (L : List X) (K : X → Nat) (c d : Nat) (len : 0<L.length)
    (countPositive : 0<sumMass L (fun _ => 1))
    (high : d*weightedSum L (fun _ => 1) K ≤ c*sumMass L (fun _ => 1)) (q : X → Nat) :
    NormalizedMax L (Budget L K c d) q ↔ Budget L K c d q ∧ sameLaw L q (fun _ => 1) :=
  uniform_feasible L len (Budget L K c d) (fun _ h => h.1) ⟨countPositive,high⟩ q

end Edition.BoundaryMaxEnt

#print axioms Edition.BoundaryMaxEnt.Budget
#print axioms Edition.BoundaryMaxEnt.leastLevel
#print axioms Edition.BoundaryMaxEnt.minimum_budget_iff
#print axioms Edition.BoundaryMaxEnt.impossible_below
#print axioms Edition.BoundaryMaxEnt.minimum_complexity
#print axioms Edition.BoundaryMaxEnt.uniform_feasible
#print axioms Edition.BoundaryMaxEnt.above_uniform_mean
