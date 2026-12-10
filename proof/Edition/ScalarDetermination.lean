import Edition.Probability
set_option genInjectivity false
namespace Edition.Probability
universe u
variable {S : Type u} {G : Grid S}

def SameCut (a b : LocatedUnitCut) : Prop := cutLE a b ∧ cutLE b a

def MarkLUB (C : MarkedOrder G) (c : LocatedUnitCut) (x : S) : Prop :=
  ∀ y, C.le x y ↔ ∀ d n, c.mem d n → C.le (G.mark d n) y

theorem markPrincipal (C : MarkedOrder G) (d n : Nat) (hn : n ≤ d+1) :
    SameCut (sourceCut C (G.mark d n)) (principalCut d n hn) := by
  have eqm (e m : Nat) :
      (sourceCut C (G.mark d n)).mem e m ↔ (principalCut d n hn).mem e m := by
    change (m ≤ e+1 ∧ C.le (G.mark e m) (G.mark d n)) ↔
      (m ≤ e+1 ∧ m*(d+1) ≤ n*(e+1))
    exact ⟨fun h => ⟨h.1,(C.markedOrder e m d n h.1 hn).mp h.2⟩,
           fun h => ⟨h.1,(C.markedOrder e m d n h.1 hn).mpr h.2⟩⟩
  exact ⟨fun _ _ _ up e m h => up e m ((eqm e m).mp h),
         fun _ _ _ up e m h => up e m ((eqm e m).mpr h)⟩

theorem principalToPoint (C : MarkedOrder G) (d n : Nat) (hn : n ≤ d+1) (y : S) :
    cutLE (principalCut d n hn) (sourceCut C y) ↔ C.le (G.mark d n) y :=
  ⟨fun h => (sourceCut_order C _ y).mp (cutLE_trans (markPrincipal C d n hn).1 h),
   fun h => cutLE_trans (markPrincipal C d n hn).2 ((sourceCut_order C _ y).mpr h)⟩

/-- The normalized coordinate is the input point's observed rational cut.
Matching all rational upper probes suffices for uniqueness. -/
theorem coordinateDetermined (C : MarkedOrder G) (x : S) (c : LocatedUnitCut) :
    SameCut (sourceCut C x) c ↔
      ∀ d n, n ≤ d+1 → (upperBound c d n ↔ C.le x (G.mark d n)) := by
  constructor
  · intro h d n valid
    exact ⟨fun k => (sourceCut_upperBound C x d n valid).mp (h.1 d n valid k),
      fun k => h.2 d n valid ((sourceCut_upperBound C x d n valid).mpr k)⟩
  · intro h
    exact ⟨fun d n valid k => (sourceCut_upperBound C x d n valid).mpr ((h d n valid).mp k),
      fun d n valid k => (h d n valid).mpr ((sourceCut_upperBound C x d n valid).mp k)⟩

/-- The reverse coordinate is exactly the least upper bound of the marked
rational points. No global choice of a supremum function occurs. -/
theorem realizerIffPointwiseLUB (C : MarkedOrder G) (c : LocatedUnitCut) (x : S) :
    SameCut (sourceCut C x) c ↔ MarkLUB C c x := by
  constructor
  · intro h y
    constructor
    · intro xy d n mem
      have part := (cutSupremum c (sourceCut C y)).mp
        (cutLE_trans h.2 ((sourceCut_order C x y).mpr xy)) d n mem
      exact (principalToPoint C d n (c.bounded mem) y).mp part
    · intro members
      have cc : cutLE c (sourceCut C y) := (cutSupremum _ _).mpr
        (fun d n mem => (principalToPoint C d n (c.bounded mem) y).mpr (members d n mem))
      exact (sourceCut_order C x y).mp (cutLE_trans h.1 cc)
  · intro lub
    apply (coordinateDetermined C x c).mpr
    intro d n hn
    constructor
    · intro ub
      exact (lub _).mpr (fun e m mem => (C.markedOrder e m d n (c.bounded mem) hn).mpr (ub e m mem))
    · intro bound e m mem
      exact (C.markedOrder e m d n (c.bounded mem) hn).mp ((lub _).mp bound e m mem)

/-- Order completeness of the original interval supplies a unique
preimage as a proposition, without a selected completion operation. -/
theorem determinedPreimage (C : MarkedOrder G) (c : LocatedUnitCut)
    (complete : ∃ x, MarkLUB C c x) :
    ∃ x, SameCut (sourceCut C x) c ∧
      ∀ y, SameCut (sourceCut C y) c → y = x := by
  obtain ⟨x,hx⟩ := complete
  have h := (realizerIffPointwiseLUB C c x).mpr hx
  refine ⟨x,h,fun y hy => C.antisymm ?_ ?_⟩
  · exact (sourceCut_order C y x).mp (cutLE_trans hy.1 h.2)
  · exact (sourceCut_order C x y).mp (cutLE_trans h.1 hy.2)
end Edition.Probability
#print axioms Edition.Probability.coordinateDetermined
#print axioms Edition.Probability.realizerIffPointwiseLUB
#print axioms Edition.Probability.determinedPreimage
