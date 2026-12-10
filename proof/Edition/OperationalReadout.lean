import Edition.Probability
import Edition.StableOperationalLifting
set_option genInjectivity false

namespace Edition.OperationalReadout
universe u v w

/-- Only Boolean identities used by the readout. Ordinary Boolean algebras
supply these on the existing event carrier; no representation by tests. -/
structure Events (E : Type u) where
  top : E
  bottom : E
  meet : E → E → E
  union : E → E → E
  complement : E → E
  below : E → E → Prop
  disjoint : E → E → Prop
  meetTop : ∀ a, meet a top = a
  distribute : ∀ z a b, meet z (union a b) = union (meet z a) (meet z b)
  disjointMeet : ∀ {a b}, disjoint a b → ∀ z, disjoint (meet z a) (meet z b)
  decompose : ∀ {a b}, below a b → ∃ r, disjoint a r ∧ union a r = b
  meetBelow : ∀ a b, below (meet a b) a
  disjointComplement : ∀ a, disjoint a (complement a)
  unionComplement : ∀ a, union a (complement a) = top
  decomposeUnion : ∀ a b, ∃ r,
    disjoint (meet a b) r ∧ union (meet a b) r = b ∧
    disjoint a r ∧ union a r = union a b

variable {E : Type u} {K : Type v} {S : Type w}

structure Raw (B : Events E) (zero : S) (top : S)
    (join : S → S → S → Prop) (op : S → S → S) where
  read : K → E → S
  topRead : ∀ c, read c B.top = top
  after : ∀ (c : K) (a : E), read c a ≠ zero → K
  meetRead : ∀ c a b (h : read c a ≠ zero),
    read c (B.meet a b) = op (read c a) (read (after c a h) b)
  disjointRead : ∀ c a b, B.disjoint a b →
    join (read c a) (read c b) (read c (B.union a b))

section Source
variable {B : Events E} {zero top : S} {join : S → S → S → Prop} {op : S → S → S}
variable (R : Raw (K := K) B zero top join op)

theorem unitAtReading (c : K) (z : E) (h : R.read c z ≠ zero) :
    op (R.read c z) top = R.read c z := by
  have eq := R.meetRead c z B.top h
  rw [B.meetTop z, R.topRead (R.after c z h)] at eq
  exact eq.symm

theorem distributionAtReading (c : K) (z a b : E) (h : R.read c z ≠ zero)
    (dis : B.disjoint a b) :
    join (R.read (R.after c z h) a) (R.read (R.after c z h) b)
      (R.read (R.after c z h) (B.union a b)) ∧
    join (op (R.read c z) (R.read (R.after c z h) a))
      (op (R.read c z) (R.read (R.after c z h) b))
      (op (R.read c z) (R.read (R.after c z h) (B.union a b))) := by
  have original := R.disjointRead c _ _ (B.disjointMeet dis z)
  rw [← B.distribute z a b, R.meetRead c z a h, R.meetRead c z b h,
    R.meetRead c z (B.union a b) h] at original
  exact ⟨R.disjointRead _ a b dis, original⟩

/-- Collect the ordinary event readouts from a single normalized additive
coordinate. The null branch consumes a comparison, not a chosen context. -/
theorem readoutLaws {Y : Type}
    (q : S → Y) (add mul : Y → Y → Y) (le : Y → Y → Prop) (n o : Y)
    (qzero : q zero = n) (qtop : q top = o)
    (antisymm : ∀ {x y}, le x y → le y x → x = y)
    (readNonneg : ∀ c a, le n (q (R.read c a)))
    (addNonneg : ∀ x y, le n y → le x (add x y))
    (comm : ∀ a b, add a b = add b a)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (additive : ∀ {a b c}, join a b c → q c = add (q a) (q b))
    (product : ∀ a b, q (op a b) = mul (q a) (q b))
    (c : K) (a b : E) :
    (∀ h : R.read c a ≠ zero, q (R.read c (B.meet a b)) =
      mul (q (R.read c a)) (q (R.read (R.after c a h) b))) ∧
    (R.read c a = zero → q (R.read c (B.meet a b)) = n) ∧
    add (q (R.read c a)) (q (R.read c (B.complement a))) = o ∧
    add (q (R.read c a)) (q (R.read c b)) =
      add (q (R.read c (B.union a b))) (q (R.read c (B.meet a b))) :=
  by
  have emono : ∀ {x y}, B.below x y → le (q (R.read c x)) (q (R.read c y)) := by
    intro x y xy
    obtain ⟨r,dis,eq⟩ := B.decompose xy
    have h := additive (R.disjointRead c x r dis)
    rw [eq] at h
    exact h.symm ▸ addNonneg _ _ (readNonneg c r)
  refine ⟨fun h => (congrArg q (R.meetRead c a b h)).trans (product _ _),?_,?_,?_⟩
  · intro h
    have v := emono (B.meetBelow a b)
    rw [h,qzero] at v
    exact antisymm v (readNonneg c _)
  · have h := additive (R.disjointRead c _ _ (B.disjointComplement a))
    rw [B.unionComplement, R.topRead, qtop] at h
    exact h.symm
  · obtain ⟨r,d,eq,ar,er⟩ := B.decomposeUnion a b
    have hb := additive (R.disjointRead c _ _ d)
    have hr := additive (R.disjointRead c _ _ ar)
    rw [eq] at hb
    rw [er] at hr
    rw [hb,hr]
    rw [assoc,comm (q (R.read c r)) (q (R.read c (B.meet a b)))]
end Source
section Lift
open Edition.Probability (Grid JoinPoint Neighborhoods)
open Edition.OperationalContinuity (OrderCore NearWithin)
variable {G : Grid S} {B : Events E} {op : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join op)

def observed (t : S × JoinPoint G) : Prop :=
  ∃ (c : K) (z a b : E) (h : R.read c z ≠ G.bottom),
    B.disjoint a b ∧ t.1 = R.read c z ∧
    t.2.left = R.read (R.after c z h) a ∧
    t.2.right = R.read (R.after c z h) b ∧
    t.2.result = R.read (R.after c z h) (B.union a b)

def curve (t : S × JoinPoint G) : S × S × S :=
  (op t.1 t.2.left, op t.1 t.2.right, op t.1 t.2.result)

/-- On the original retained join graph, the same stable-law lift closes
each measured Boolean distributivity check. Only the topology and actual
joint observation hypotheses of the source remain to be connected. -/
theorem distributeOnOriginalGraph
    (N : Neighborhoods (S × JoinPoint G)) (M : Neighborhoods (S × S × S))
    (violation : (S × S × S) → Prop)
    (dense : ∀ x V, N.near x V → ∃ p, observed R p ∧ V p)
    (control : NearWithin N M (curve (G := G) (op := op)))
    (openBad : ∀ y, violation y → ∃ U, M.near y U ∧
      ∀ t, U t → G.join t.1 t.2.1 t.2.2 → False)
    (complete : ∀ y, (¬ violation y) → G.join y.1 y.2.1 y.2.2)
    (t : S × JoinPoint G) :
    G.join (op t.1 t.2.left) (op t.1 t.2.right) (op t.1 t.2.result) := by
  apply Edition.OperationalContinuity.liftStableLaw N M (curve (G := G) (op := op))
    (observed R) (fun t => G.join t.1 t.2.1 t.2.2) violation dense _ control openBad complete t
  intro p read
  obtain ⟨c,z,a,b,h,dis,first,left,right,out⟩ := read
  change G.join (op p.1 p.2.left) (op p.1 p.2.right) (op p.1 p.2.result)
  rw [first,left,right,out]
  exact (distributionAtReading R c z a b h dis).2

/-- For the normalized numerical graph, exactly three strict comparisons
detect absence: crossing capacity or falling on either side of the sum. -/
theorem sumGraphViolations {A : Type} (D : OrderCore A)
    (antisymm : ∀ {a b}, D.le a b → D.le b a → a = b)
    (sum result one : A) :
    (¬ (D.lt one sum ∨ D.lt result sum ∨ D.lt sum result)) ↔
    (D.le sum one ∧ sum = result) := by
  constructor
  · intro no
    exact ⟨D.closed (fun bad => no (Or.inl bad)),
      antisymm (D.closed (fun bad => no (Or.inr (Or.inl bad))))
        (D.closed (fun bad => no (Or.inr (Or.inr bad))))⟩
  · intro ok bad
    rcases bad with cap | low | high
    · exact D.incompatible cap ok.1
    · have same : D.lt result result := ok.2 ▸ low
      exact D.incompatible same (D.weak same)
    · have same : D.lt result result := ok.2 ▸ high
      exact D.incompatible same (D.weak same)
end Lift

end Edition.OperationalReadout

#print axioms Edition.OperationalReadout.unitAtReading
#print axioms Edition.OperationalReadout.distributionAtReading
#print axioms Edition.OperationalReadout.readoutLaws

#print axioms Edition.OperationalReadout.distributeOnOriginalGraph
#print axioms Edition.OperationalReadout.sumGraphViolations
