/-! Constructive scalar rigidity for the marked subdivisions in §9. -/
set_option genInjectivity false

namespace Edition.Probability

universe u v w t

/-- Denominator index d denotes d+1. Only the indices n ≤ d+1 label points.
The join relation records admissible triples, including the rational steps. -/
structure Grid (S : Type u) where
  bottom : S
  top : S
  mark : Nat → Nat → S
  join : S → S → S → Prop
  first : ∀ d, mark d 0 = bottom
  last : ∀ d, mark d (d+1) = top
  step : ∀ d k, k < d+1 → join (mark d k) (mark d 1) (mark d (k+1))

/-- The additive target uses strict order to distinguish unequal values.
Commutativity and completeness are unnecessary for the subdivision argument. -/
structure OrderedAddition (Y : Type v) where
  zero : Y
  add : Y → Y → Y
  zero_add : ∀ x, add zero x = x
  lt : Y → Y → Prop
  tight : ∀ {x y}, (¬ lt x y) → (¬ lt y x) → x = y
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  add_left : ∀ x {a b}, lt a b → lt (add x a) (add x b)
  add_right : ∀ x {a b}, lt a b → lt (add a x) (add b x)

def multiple {Y : Type v} (A : OrderedAddition Y) (x : Y) : Nat → Y
  | 0 => A.zero
  | n+1 => A.add (multiple A x n) x

private theorem injectiveOfStrict {Y : Type v} (A : OrderedAddition Y)
    (f : Y → Y) (strict : ∀ {a b}, A.lt a b → A.lt (f a) (f b))
    {a b} (e : f a = f b) : a = b := by
  apply A.tight
  · intro h
    have h' := strict h
    rw [e] at h'
    exact A.irrefl _ h'
  · intro h
    have h' := strict h
    rw [e] at h'
    exact A.irrefl _ h'

theorem multiple_cancel {Y : Type v} (A : OrderedAddition Y) (d : Nat) {a b : Y}
    (h : multiple A a (d+1) = multiple A b (d+1)) : a = b := by
  apply injectiveOfStrict A (fun x => multiple A x (d+1)) _ h
  intro x y xy
  clear h
  induction d with
  | zero => exact A.add_left A.zero xy
  | succ n ih =>
    exact A.trans (A.add_right x ih) (A.add_left (multiple A y (n+1)) xy)

/-- A map respecting all measured joins. -/
def Additive {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (f : S → Y) : Prop := ∀ {x y z}, G.join x y z → f z = A.add (f x) (f y)

theorem bottomValue {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (f : S → Y) (hf : Additive G A f) : f G.bottom = A.zero := by
  have first := hf (G.step 0 0 (Nat.zero_lt_succ 0))
  have e : A.add (f G.bottom) (f (G.mark 0 1)) = A.add A.zero (f (G.mark 0 1)) := by
    rw [← G.first 0, ← first, A.zero_add]
  exact injectiveOfStrict A (fun x => A.add x (f (G.mark 0 1))) (A.add_right _) e

theorem gridValue {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (f : S → Y) (hf : Additive G A f) (d n : Nat) (valid : n ≤ d+1) :
    f (G.mark d n) = multiple A (f (G.mark d 1)) n := by
  induction n with
  | zero => exact (congrArg f (G.first d)).trans (bottomValue G A f hf)
  | succ n ih =>
    have e := hf (G.step d n valid)
    exact e.trans (congrArg (fun y => A.add y (f (G.mark d 1)))
      (ih (Nat.le_trans (Nat.le_succ n) valid)))

/-- The common top value determines every equal rational part, in every row. -/
theorem rigidOnMarks {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (f g : S → Y) (hf : Additive G A f) (hg : Additive G A g)
    (htop : f G.top = g G.top) (d n : Nat) (valid : n ≤ d+1) :
    f (G.mark d n) = g (G.mark d n) := by
  have rightEnd : f (G.mark d (d+1)) = g (G.mark d (d+1)) := by
    rw [G.last d, htop]
  have eqUnit := multiple_cancel A d
    ((gridValue G A f hf d (d+1) (Nat.le_refl _)).symm.trans
     (rightEnd.trans (gridValue G A g hg d (d+1) (Nat.le_refl _))))
  exact (gridValue G A f hf d n valid).trans
    ((congrArg (fun x => multiple A x n) eqUnit).trans (gridValue G A g hg d n valid).symm)

/-- Intersections of neighborhoods are neighborhoods. Only this operation
on neighborhoods is needed to apply density simultaneously to two tests. -/
structure Neighborhoods (S : Type u) where
  near : S → (S → Prop) → Prop
  inter : ∀ {x U V}, near x U → near x V → near x (fun a => U a ∧ V a)

def Continuous {S : Type u} {Y : Type v} (N : Neighborhoods S) (M : Neighborhoods Y)
    (f : S → Y) : Prop := ∀ x U, M.near (f x) U → N.near x (fun a => U (f a))

def DenseMarks {S : Type u} (G : Grid S) (N : Neighborhoods S) : Prop :=
  ∀ x U, N.near x U → ∃ d n, n ≤ d+1 ∧ U (G.mark d n)

def Separated {Y : Type v} (M : Neighborhoods Y) : Prop :=
  ∀ {y z : Y}, y ≠ z → ∃ U V, M.near y U ∧ M.near z V ∧ ∀ a, U a → V a → False

/-- Two continuous readings agree at any point in the closure of their
agreement set. This tests intersecting neighborhoods and selects no sequence. -/
theorem agreementAtClosure {S : Type u} {Y : Type v} (A : OrderedAddition Y)
    (N : Neighborhoods S) (M : Neighborhoods Y) (sep : Separated M)
    (D : S → Prop) (f g : S → Y) (cf : Continuous N M f) (cg : Continuous N M g)
    (agree : ∀ t, D t → f t = g t) (x : S)
    (closure : ∀ U, N.near x U → ∃ t, D t ∧ U t) : f x = g x := by
  have impossible (ne : f x ≠ g x) : False := by
    obtain ⟨U,V,hu,hv,disjoint⟩ := sep ne
    obtain ⟨t,dt,fu,gv⟩ := closure _ (N.inter (cf x U hu) (cg x V hv))
    exact disjoint _ ((agree t dt) ▸ fu) gv
  apply A.tight
  · intro h
    exact impossible (fun e => A.irrefl _ (e ▸ h))
  · intro h
    exact impossible (fun e => A.irrefl _ (e.symm ▸ h))

theorem denseAgreement {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (N : Neighborhoods S) (M : Neighborhoods Y) (dense : DenseMarks G N)
    (sep : Separated M) (f g : S → Y) (cf : Continuous N M f) (cg : Continuous N M g)
    (onGrid : ∀ d n, n ≤ d+1 → f (G.mark d n) = g (G.mark d n)) (x : S) :
    f x = g x := by
  refine agreementAtClosure A N M sep (fun t => ∃ d n, n ≤ d+1 ∧ G.mark d n = t) f g cf cg ?_ x ?_
  · rintro _ ⟨d,n,bound,rfl⟩
    exact onGrid d n bound
  · intro U hx
    obtain ⟨d,n,bound,mem⟩ := dense x U hx
    exact ⟨G.mark d n, ⟨d,n,bound,rfl⟩, mem⟩

/-- Uniqueness is pointwise throughout the carrier, with the topology and
the readouts' continuity given explicitly. -/
theorem calibrationUnique {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (N : Neighborhoods S) (M : Neighborhoods Y) (dense : DenseMarks G N)
    (sep : Separated M) (f g : S → Y) (hf : Additive G A f) (hg : Additive G A g)
    (htop : f G.top = g G.top) (cf : Continuous N M f) (cg : Continuous N M g) (x : S) :
    f x = g x :=
  denseAgreement G A N M dense sep f g cf cg (rigidOnMarks G A f g hf hg htop) x

/-- A right-unit conjunction preserving disjoint joins becomes ordinary
multiplication on the calibrated scale, at every scalar including zero. -/
theorem productOnScale {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (N : Neighborhoods S) (M : Neighborhoods Y) (dense : DenseMarks G N) (sep : Separated M)
    (p : S → Y) (additive : Additive G A p) (one : Y) (normalized : p G.top = one)
    (mul : Y → Y → Y) (mulOne : ∀ y, mul y one = y)
    (distrib : ∀ y a b, mul y (A.add a b) = A.add (mul y a) (mul y b))
    (op : S → S → S) (rightUnit : ∀ z, op z G.top = z)
    (respectsJoin : ∀ z {a b c}, G.join a b c → G.join (op z a) (op z b) (op z c))
    (z : S) (cSection : Continuous N M (fun x => p (op z x)))
    (cProduct : Continuous N M (fun x => mul (p z) (p x))) (x : S) :
    p (op z x) = mul (p z) (p x) := by
  apply calibrationUnique G A N M dense sep _ _ _ _ _ cSection cProduct x
  · exact fun h => additive (respectsJoin z h)
  · intro a b c h
    exact (congrArg (mul (p z)) (additive h)).trans (distrib _ _ _)
  · change p (op z G.top) = mul (p z) (p G.top)
    rw [rightUnit, normalized, mulOne]

/-- Construct the lower rational readout itself as a predicate on raw
fraction presentations. No quotient of fractions or choice of supremum enters. -/
def lowerCut {S : Type u} (G : Grid S) (le : S → S → Prop)
    (x : S) (d n : Nat) : Prop := n ≤ d+1 ∧ le (G.mark d n) x

theorem lowerCutOrder {S : Type u} (G : Grid S) (le lt : S → S → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (closedOrder : ∀ {x y}, (¬ lt y x) → le x y) (incompatible : ∀ {x y}, lt x y → ¬ le y x)
    (between : ∀ {x y}, lt x y → ∃ d n, n ≤ d+1 ∧ lt x (G.mark d n) ∧ le (G.mark d n) y)
    (x y : S) : (∀ d n, lowerCut G le x d n → lowerCut G le y d n) ↔ le x y := by
  constructor
  · intro incl
    apply closedOrder
    intro h
    obtain ⟨d,n,bound,above,below⟩ := between h
    exact incompatible above (incl d n ⟨bound,below⟩).2
  · intro h d n hx
    exact ⟨hx.1, trans hx.2 h⟩

theorem lowerCutAtMark {S : Type u} (G : Grid S) (le : S → S → Prop)
    (markedOrder : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
      (le (G.mark d n) (G.mark e m) ↔ n*(e+1) ≤ m*(d+1)))
    (e m : Nat) (hm : m ≤ e+1) (d n : Nat) :
    lowerCut G le (G.mark e m) d n ↔ n ≤ d+1 ∧ n*(e+1) ≤ m*(d+1) :=
  ⟨fun h => ⟨h.1, (markedOrder d n e m h.1 hm).mp h.2⟩,
   fun h => ⟨h.1, (markedOrder d n e m h.1 hm).mpr h.2⟩⟩

/-- The actual admissible graph is the domain on which addition is extended. -/
structure JoinPoint {S : Type u} (G : Grid S) where
  left : S
  right : S
  result : S
  valid : G.join left right result

def RationalJoin {S : Type u} (G : Grid S) (t : JoinPoint G) : Prop :=
  ∃ d i j, i+j ≤ d+1 ∧ t.left = G.mark d i ∧
    t.right = G.mark d j ∧ t.result = G.mark d (i+j)

/-- Agreement with ordinary addition on rational labels extends to the full
admissible graph, including its boundary, given the displayed graph density. -/
theorem additiveFromRationalJoins {S : Type u} {Y : Type v} (G : Grid S) (A : OrderedAddition Y)
    (T : Neighborhoods (JoinPoint G)) (M : Neighborhoods Y) (sep : Separated M)
    (p : S → Y)
    (rational : ∀ d i j, i+j ≤ d+1 →
      p (G.mark d (i+j)) = A.add (p (G.mark d i)) (p (G.mark d j)))
    (dense : ∀ t U, T.near t U → ∃ q, RationalJoin G q ∧ U q)
    (cResult : Continuous T M (fun t => p t.result))
    (cSum : Continuous T M (fun t => A.add (p t.left) (p t.right))) :
    Additive G A p := by
  intro x y z h
  apply agreementAtClosure A T M sep (RationalJoin G) _ _ cResult cSum _ ⟨x,y,z,h⟩ (dense _)
  intro q hq
  obtain ⟨d,i,j,hcap,hl,hr,hz⟩ := hq
  change p q.result = A.add (p q.left) (p q.right)
  rw [hl,hr,hz]
  exact rational d i j hcap

private theorem natProductAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a*b*c+a*b = a*(b*c+b)
    rw [ih,Nat.mul_add]

/-- On a single row of d+1 equal parts, integer counts give the normalized
rational probability exactly by cross multiplication, at every numerator. -/
theorem finiteRowProportion (d : Nat) (m : Nat → Nat) (bottom : m 0 = 0)
    (step : ∀ k, k < d+1 → m (k+1) = m k + m 1) (n : Nat) (valid : n ≤ d+1) :
    m n * (d+1) = m (d+1) * n := by
  have row (k : Nat) (bound : k ≤ d+1) : m k = m 1 * k := by
    induction k with
    | zero => exact bottom
    | succ k ih =>
      exact (step k bound).trans (congrArg (fun x => x + m 1) (ih (Nat.le_trans (Nat.le_succ k) bound)))
  calc
    m n * (d+1) = (m 1 * n) * (d+1) := congrArg (fun x => x*(d+1)) (row n valid)
    _ = m 1 * (n*(d+1)) := natProductAssoc _ _ _
    _ = m 1 * ((d+1)*n) := congrArg (fun x => m 1 * x) (Nat.mul_comm _ _)
    _ = (m 1*(d+1)) * n := (natProductAssoc _ _ _).symm
    _ = m (d+1) * n := congrArg (fun x => x*n) (row (d+1) (Nat.le_refl _)).symm

/-- A bounded, inhabited lower cut on unit rational labels. Between any two
strictly separated rational probes, either the smaller belongs or the larger
does not. Equivalent fractional presentations agree by downward closure. -/
structure LocatedUnitCut where
  mem : Nat → Nat → Prop
  atZero : mem 0 0
  bounded : ∀ {d n}, mem d n → n ≤ d+1
  lower : ∀ d n e m, n ≤ d+1 → n*(e+1) ≤ m*(d+1) → mem e m → mem d n
  located : ∀ d n e m, n ≤ d+1 → m ≤ e+1 → n*(e+1) < m*(d+1) →
    mem d n ∨ ¬ mem e m

/-- Order data, with comparisons at separated rational probes and dense
strictly intervening labels. Scalar trichotomy is unnecessary. -/
structure MarkedOrder {S : Type u} (G : Grid S) where
  le : S → S → Prop
  lt : S → S → Prop
  refl : ∀ x, le x x
  bottom_le : ∀ x, le G.bottom x
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  closedOrder : ∀ {x y}, (¬ lt y x) → le x y
  locate : ∀ x d n e m, n ≤ d+1 → m ≤ e+1 → n*(e+1) < m*(d+1) →
    le (G.mark d n) x ∨ lt x (G.mark e m)
  weak : ∀ {x y}, lt x y → le x y
  incompatible : ∀ {x y}, lt x y → ¬ le y x
  between : ∀ {x y}, lt x y → ∃ d n, n ≤ d+1 ∧ lt x (G.mark d n) ∧ lt (G.mark d n) y
  markedOrder : ∀ d n e m, n ≤ d+1 → m ≤ e+1 →
    (le (G.mark d n) (G.mark e m) ↔ n*(e+1) ≤ m*(d+1))
/-- Completion supplies least upper bounds only for located, bounded,
inhabited unit cuts. It supplies no map between two scales. -/
structure CompleteMarks {S : Type u} (G : Grid S) extends MarkedOrder G where
  sup : LocatedUnitCut → S
  sup_le : ∀ D y, le (sup D) y ↔ ∀ d n, n ≤ d+1 → D.mem d n → le (G.mark d n) y

/-- A scalar supplies a located cut using only comparisons in its own order. -/
def sourceCut {S : Type u} {G : Grid S} (C : MarkedOrder G) (x : S) : LocatedUnitCut where
  mem := lowerCut G C.le x
  atZero := ⟨Nat.zero_le _, (G.first 0).symm ▸ C.bottom_le x⟩
  bounded := fun h => h.1
  lower d n e m bound le hm :=
    ⟨bound,C.trans ((C.markedOrder d n e m bound hm.1).mpr le) hm.2⟩
  located d n e m hn hm gap := by
    rcases C.locate x d n e m hn hm gap with h | h
    · exact Or.inl ⟨hn,h⟩
    · exact Or.inr (fun upper => C.incompatible h upper.2)

/-- Regraduation by the supremum of the source cut in the target. -/
def regraduate {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (x : S) : Y :=
  D.sup (sourceCut C.toMarkedOrder x)

private theorem belowOfUpperMarks {S : Type u} {G : Grid S} (C : MarkedOrder G) (x y : S)
    (h : ∀ d n, n ≤ d+1 → C.le y (G.mark d n) → C.le x (G.mark d n)) :
    C.le x y := by
  apply C.closedOrder
  intro gap
  obtain ⟨d,n,valid,ym,mx⟩ := C.between gap
  exact C.incompatible mx (h d n valid (C.weak ym))

theorem regraduate_le_mark {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (x : S) (d n : Nat) (bound : n ≤ d+1) :
    D.le (regraduate C D x) (H.mark d n) ↔ C.le x (G.mark d n) := by
  constructor
  · intro h
    have up := (D.sup_le _ _).mp h
    apply (lowerCutOrder G C.le C.lt C.trans C.closedOrder C.incompatible _ x (G.mark d n)).mp
    · intro i j member
      have hm := up i j member.1 member
      exact ⟨member.1, (C.markedOrder i j d n member.1 bound).mpr
        ((D.markedOrder i j d n member.1 bound).mp hm)⟩
    · intro a b hab
      obtain ⟨i,j,hj,aj,jb⟩ := C.between hab
      exact ⟨i,j,hj,aj,C.weak jb⟩
  · intro h
    apply (D.sup_le _ _).mpr
    intro i j valid member
    exact (D.markedOrder i j d n valid bound).mpr
      ((C.markedOrder i j d n valid bound).mp (C.trans member.2 h))

theorem regraduate_mono {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) {x y : S} (h : C.le x y) :
    D.le (regraduate C D x) (regraduate C D y) := by
  apply (D.sup_le _ _).mpr
  intro d n hn member
  exact (D.sup_le _ _).mp (D.refl (regraduate C D y)) d n hn ⟨hn,C.trans member.2 h⟩

theorem regraduate_mark {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (d n : Nat) (bound : n ≤ d+1) :
    regraduate C D (G.mark d n) = H.mark d n := by
  apply D.antisymm
  · exact (regraduate_le_mark C D _ d n bound).mpr (C.refl _)
  · exact (D.sup_le _ _).mp (D.refl (regraduate C D (G.mark d n))) d n bound ⟨bound,C.refl _⟩

theorem regraduate_roundTrip {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (x : S) :
    regraduate D C (regraduate C D x) = x := by
  have eqv (d n : Nat) (hn : n ≤ d+1) :
      C.le (regraduate D C (regraduate C D x)) (G.mark d n) ↔ C.le x (G.mark d n) :=
    (regraduate_le_mark D C _ d n hn).trans (regraduate_le_mark C D _ d n hn)
  exact C.antisymm (belowOfUpperMarks C.toMarkedOrder _ _ (fun d n hn => (eqv d n hn).mpr))
    (belowOfUpperMarks C.toMarkedOrder _ _ (fun d n hn => (eqv d n hn).mp))

theorem regraduate_order_iff {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (x y : S) :
    D.le (regraduate C D x) (regraduate C D y) ↔ C.le x y := by
  constructor
  · intro h
    have e := regraduate_mono D C h
    rw [regraduate_roundTrip, regraduate_roundTrip] at e
    exact e
  · exact regraduate_mono C D

/-- The constructed coordinate is additive if target rational labels add and
both evaluated sides are continuous on the approximated admissible graph. -/
theorem regraduate_additive {S : Type u} {Y : Type v} {Z : Type w} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (A : OrderedAddition Z) (value : Y → Z)
    (T : Neighborhoods (JoinPoint G)) (M : Neighborhoods Z) (sep : Separated M)
    (labels : ∀ d i j, i+j ≤ d+1 →
      value (H.mark d (i+j)) = A.add (value (H.mark d i)) (value (H.mark d j)))
    (dense : ∀ t U, T.near t U → ∃ q, RationalJoin G q ∧ U q)
    (cResult : Continuous T M (fun t => value (regraduate C D t.result)))
    (cSum : Continuous T M (fun t => A.add (value (regraduate C D t.left)) (value (regraduate C D t.right)))) :
    Additive G A (fun x => value (regraduate C D x)) := by
  have rational (d i j : Nat) (h : i+j ≤ d+1) :
      value (regraduate C D (G.mark d (i+j))) =
        A.add (value (regraduate C D (G.mark d i))) (value (regraduate C D (G.mark d j))) := by
    have hi := Nat.le_trans (Nat.le_add_right i j) h
    have hj := Nat.le_trans (Nat.le_add_left j i) h
    rw [regraduate_mark C D d (i+j) h, regraduate_mark C D d i hi, regraduate_mark C D d j hj]
    exact labels d i j h
  intro x y z h
  exact additiveFromRationalJoins G A T M sep (fun t => value (regraduate C D t)) rational dense cResult cSum h

private theorem swapOuter (u v w : Nat) : u*(v*w) = w*(v*u) :=
  (natProductAssoc u v w).symm.trans
    ((Nat.mul_comm (u*v) w).trans (congrArg (fun t => w*t) (Nat.mul_comm u v)))

private theorem fractionTrans {d n e m f k : Nat}
    (a : n*(e+1) ≤ m*(d+1)) (b : m*(f+1) ≤ k*(e+1)) :
    n*(f+1) ≤ k*(d+1) :=
  Nat.le_of_mul_le_mul_left (c := e+1) (calc
    (e+1)*(n*(f+1)) = (f+1)*(n*(e+1)) := swapOuter _ _ _
    _ ≤ (f+1)*(m*(d+1)) := Nat.mul_le_mul_left _ a
    _ = (d+1)*(m*(f+1)) := swapOuter _ _ _
    _ ≤ (d+1)*(k*(e+1)) := Nat.mul_le_mul_left _ b
    _ = (e+1)*(k*(d+1)) := swapOuter _ _ _) (Nat.zero_lt_succ _)

/-- The actual point n/(d+1) in the cut presentation. -/
def principalCut (d n : Nat) (_hn : n ≤ d+1) : LocatedUnitCut where
  mem e m := m ≤ e+1 ∧ m*(d+1) ≤ n*(e+1)
  atZero := ⟨Nat.zero_le _, by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
  bounded := fun h => h.1
  lower _ _ _ _ valid below other := ⟨valid,fractionTrans below other.2⟩
  located i a j b ha _ gap := by
    if h : a*(d+1) ≤ n*(i+1) then exact Or.inl ⟨ha,h⟩
    else exact Or.inr (fun upper => h (fractionTrans (Nat.le_of_lt gap) upper.2))

/-- A rational upper bound is an observation on every represented cut. -/
def upperBound (c : LocatedUnitCut) (d n : Nat) : Prop :=
  ∀ e m, c.mem e m → m*(d+1) ≤ n*(e+1)

/-- Order in the cut presentation is comparison on rational upper probes. -/
def cutLE (a b : LocatedUnitCut) : Prop :=
  ∀ d n, n ≤ d+1 → upperBound b d n → upperBound a d n

theorem principalCut_order (d n e m : Nat) (hn : n ≤ d+1) (hm : m ≤ e+1) :
    cutLE (principalCut d n hn) (principalCut e m hm) ↔ n*(e+1) ≤ m*(d+1) := by
  constructor
  · intro h
    exact h e m hm (fun _ _ v => v.2) d n ⟨hn,Nat.le_refl _⟩
  · intro h i a _ upper j b member
    exact fractionTrans (fractionTrans member.2 h) (upper e m ⟨hm,Nat.le_refl _⟩)

/-- Concrete completion theorem at the level of rational observations:
c itself is the least upper bound of its principal rational points. -/
theorem cutSupremum (c b : LocatedUnitCut) :
    cutLE c b ↔ ∀ d n (h : c.mem d n), cutLE (principalCut d n (c.bounded h)) b := by
  constructor
  · intro cb d n hn e m valid up i k member
    exact fractionTrans member.2 (cb e m valid up d n hn)
  · intro each e m valid up d n hn
    exact each d n hn e m valid up d n ⟨c.bounded hn,Nat.le_refl _⟩

theorem cutLE_refl (c : LocatedUnitCut) : cutLE c c :=
  fun _ _ _ h => h

theorem cutLE_trans {c b a : LocatedUnitCut} (cb : cutLE c b) (ba : cutLE b a) : cutLE c a :=
  fun d n hn up => cb d n hn (ba d n hn up)

theorem sourceCut_upperBound {S : Type u} {G : Grid S} (C : MarkedOrder G) (x : S)
    (d n : Nat) (hn : n ≤ d+1) : upperBound (sourceCut C x) d n ↔ C.le x (G.mark d n) := by
  constructor
  · intro major
    apply (lowerCutOrder G C.le C.lt C.trans C.closedOrder C.incompatible _ x (G.mark d n)).mp
    · intro e m mem
      exact ⟨mem.1,(C.markedOrder e m d n mem.1 hn).mpr (major e m mem)⟩
    · intro a b h
      obtain ⟨e,m,valid,am,mb⟩ := C.between h
      exact ⟨e,m,valid,am,C.weak mb⟩
  · intro le e m point
    exact (C.markedOrder e m d n point.1 hn).mp (C.trans point.2 le)

/-- Forward calibration into actual predicate cuts already reflects the full
input order. This endpoint uses no supremum operation on either side. -/
theorem sourceCut_order {S : Type u} {G : Grid S} (C : MarkedOrder G) (x y : S) :
    cutLE (sourceCut C x) (sourceCut C y) ↔ C.le x y := by
  constructor
  · intro h
    apply belowOfUpperMarks C x y
    intro d n hn ym
    exact (sourceCut_upperBound C x d n hn).mp
      (h d n hn ((sourceCut_upperBound C y d n hn).mpr ym))
  · intro xy d n hn ub
    exact (sourceCut_upperBound C x d n hn).mpr
      (C.trans xy ((sourceCut_upperBound C y d n hn).mp ub))

theorem regraduate_endpoints {S : Type u} {Y : Type v} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) :
    regraduate C D G.bottom = H.bottom ∧ regraduate C D G.top = H.top := by
  constructor
  · exact (congrArg (regraduate C D) (G.first 0)).symm.trans
      ((regraduate_mark C D 0 0 (Nat.zero_le _)).trans (H.first 0))
  · exact (congrArg (regraduate C D) (G.last 0)).symm.trans
      ((regraduate_mark C D 0 1 (Nat.le_refl _)).trans (H.last 0))

/-- The product is derived on the explicit regraduation from the rational grid
and the displayed topological and distributive data. No numerical law for
the source conjunction or global additive map is an input. -/
theorem markedProduct {S : Type u} {Y : Type v} {Z : Type w} {G : Grid S} {H : Grid Y}
    (C : CompleteMarks G) (D : CompleteMarks H) (A : OrderedAddition Z) (value : Y → Z)
    (N : Neighborhoods S) (T : Neighborhoods (JoinPoint G)) (M : Neighborhoods Z)
    (dm : DenseMarks G N) (sep : Separated M)
    (labels : ∀ d i j, i+j ≤ d+1 →
      value (H.mark d (i+j)) = A.add (value (H.mark d i)) (value (H.mark d j)))
    (dj : ∀ t U, T.near t U → ∃ q, RationalJoin G q ∧ U q)
    (cResult : Continuous T M (fun t => value (regraduate C D t.result)))
    (cSum : Continuous T M (fun t => A.add (value (regraduate C D t.left)) (value (regraduate C D t.right))))
    (mul : Z → Z → Z) (mulOne : ∀ y, mul y (value H.top) = y)
    (distrib : ∀ y a b, mul y (A.add a b) = A.add (mul y a) (mul y b))
    (op : S → S → S) (rightUnit : ∀ z, op z G.top = z)
    (respectsJoin : ∀ z {a b c}, G.join a b c → G.join (op z a) (op z b) (op z c))
    (z x : S) (cSection : Continuous N M (fun t => value (regraduate C D (op z t))))
    (cProduct : Continuous N M (fun t => mul (value (regraduate C D z)) (value (regraduate C D t)))) :
    value (regraduate C D (op z x)) = mul (value (regraduate C D z)) (value (regraduate C D x)) :=
  productOnScale G A N M dm sep (fun t => value (regraduate C D t))
    (regraduate_additive C D A value T M sep labels dj cResult cSum)
    (value H.top) (congrArg value (regraduate_endpoints C D).2) mul mulOne distrib op rightUnit
    respectsJoin z cSection cProduct x

/-- Boolean events are tests. The readout respects pointwise agreement, so no
equality of functions or general proposition extensionality is required. -/
def DisjointTests {Ω : Type u} (a b : Ω → Bool) : Prop :=
  ∀ w, a w = true → b w = true → False

structure BooleanMeasurements (Ω : Type u) (K : Type v) {S : Type w}
    (G : Grid S) (op : S → S → S) where
  read : K → (Ω → Bool) → S
  agrees : ∀ c a b, (∀ w, a w = b w) → read c a = read c b
  certain : ∀ c, read c (fun _ => true) = G.top
  after : ∀ c a, read c a ≠ G.bottom → K
  meet : ∀ c a b (h : read c a ≠ G.bottom),
    read c (fun w => a w && b w) = op (read c a) (read (after c a h) b)
  union : ∀ c a b, DisjointTests a b → G.join (read c a) (read c b) (read c (fun w => a w || b w))

private theorem and_right_true (x y : Bool) : (x && y) = true → y = true := by
  cases x <;> cases y <;> intro h <;> first | rfl | exact h

theorem distributiveAtReading {Ω : Type u} {K : Type v} {S : Type w} {G : Grid S} {op : S → S → S}
    (R : BooleanMeasurements Ω K G op) (c : K) (z a b : Ω → Bool)
    (hz : R.read c z ≠ G.bottom) (disj : DisjointTests a b) :
    let next := R.after c z hz
    G.join (R.read next a) (R.read next b) (R.read next (fun w => a w || b w)) ∧
    G.join (op (R.read c z) (R.read next a)) (op (R.read c z) (R.read next b))
      (op (R.read c z) (R.read next (fun w => a w || b w))) := by
  refine ⟨R.union _ _ _ disj,?_⟩
  have subdisj : DisjointTests (fun w => z w && a w) (fun w => z w && b w) :=
    fun w za zb => disj w (and_right_true _ _ za) (and_right_true _ _ zb)
  have written := R.union c _ _ subdisj
  have exactUnion := R.agrees c (fun w => (z w && a w) || (z w && b w))
    (fun w => z w && (a w || b w)) (fun w => by cases z w <;> cases a w <;> cases b w <;> rfl)
  rw [exactUnion,R.meet c z a hz,R.meet c z b hz,R.meet c z _ hz] at written
  exact written

theorem rightUnitAtReading {Ω : Type u} {K : Type v} {S : Type w} {G : Grid S} {op : S → S → S}
    (R : BooleanMeasurements Ω K G op) (c : K) (z : Ω → Bool) (hz : R.read c z ≠ G.bottom) :
    op (R.read c z) G.top = R.read c z := by
  have meet := R.meet c z (fun _ => true) hz
  rw [R.certain] at meet
  exact meet.symm.trans (R.agrees _ _ _ (fun w => by cases z w <;> rfl))

/-- Simultaneous measurement includes the union in the same refined context. -/
def ObservedJoin {Ω : Type u} {K : Type v} {S : Type w} {G : Grid S} {op : S → S → S}
    (R : BooleanMeasurements Ω K G op) (q : S × JoinPoint G) : Prop :=
  ∃ (c : K) (z a b : Ω → Bool) (hz : R.read c z ≠ G.bottom),
    DisjointTests a b ∧ q.1 = R.read c z ∧
    q.2.left = R.read (R.after c z hz) a ∧ q.2.right = R.read (R.after c z hz) b ∧
    q.2.result = R.read (R.after c z hz) (fun w => a w || b w)

def ClosedPredicate {S : Type u} (N : Neighborhoods S) (D : S → Prop) : Prop :=
  ∀ x, (∀ U, N.near x U → ∃ y, D y ∧ U y) → D x

/-- The equalizer of two continuous maps into a separated space with stable
value equality is closed. -/
theorem closedEqualizer {X : Type u} {Y : Type v} (N : Neighborhoods X) (M : Neighborhoods Y)
    (sep : Separated M) (stable : ∀ a b : Y, (¬ ¬ a = b) → a = b)
    (f g : X → Y) (cf : Continuous N M f) (cg : Continuous N M g) :
    ClosedPredicate N (fun x => f x = g x) := by
  intro x closure
  apply stable
  intro ne
  obtain ⟨U,V,hu,hv,dis⟩ := sep ne
  obtain ⟨t,e,fu,gv⟩ := closure _ (N.inter (cf x U hu) (cg x V hv))
  exact dis _ (e ▸ fu) gv

private theorem markedStable {S : Type u} {G : Grid S} (C : MarkedOrder G)
    (a b : S) (nn : ¬ ¬ a = b) : a = b := by
  apply C.antisymm
  · apply C.closedOrder
    exact fun ba => nn (fun e => C.incompatible ba (e ▸ C.refl a))
  · apply C.closedOrder
    exact fun ab => nn (fun e => C.incompatible ab (e ▸ C.refl a))

/-- Extend Boolean distributivity to each admissible scalar triple by
continuity into the closed original join graph and joint measurement density. -/
theorem distributiveFromReadings {Ω : Type u} {K : Type v} {S : Type w} {G : Grid S} {op : S → S → S}
    (R : BooleanMeasurements Ω K G op) (T : Neighborhoods (S × JoinPoint G)) (F : Neighborhoods (S × S × S))
    (dense : ∀ t U, T.near t U → ∃ q, ObservedJoin R q ∧ U q)
    (closedGraph : ClosedPredicate F (fun t => G.join t.1 t.2.1 t.2.2))
    (cont : Continuous T F (fun q =>
      (op q.1 q.2.left,op q.1 q.2.right,op q.1 q.2.result)))
    (z : S) {a b e : S} (h : G.join a b e) : G.join (op z a) (op z b) (op z e) := by
  apply closedGraph (op z a,op z b,op z e)
  intro U mem
  let t : S × JoinPoint G := (z,⟨a,b,e,h⟩)
  obtain ⟨q,obs,uq⟩ := dense t _ (cont t U mem)
  refine ⟨_,?_,uq⟩
  obtain ⟨c,z',a',b',pos,disj,hz,hl,hr,he⟩ := obs
  change G.join (op q.1 q.2.left) (op q.1 q.2.right) (op q.1 q.2.result)
  rw [hz,hl,hr,he]
  exact (distributiveAtReading R c z' a' b' pos disj).2

/-- The same joint measurement density projects onto the first coordinate.
The scalar unit follows from certainty and the Boolean meet on those observations. -/
theorem rightUnitFromReadings {Ω : Type u} {K : Type v} {S : Type w} {G : Grid S} {op : S → S → S}
    (R : BooleanMeasurements Ω K G op) (T : Neighborhoods (S × JoinPoint G)) (N : Neighborhoods S)
    (dense : ∀ t U, T.near t U → ∃ q, ObservedJoin R q ∧ U q)
    (projection : Continuous T N Prod.fst) (C : MarkedOrder G) (sep : Separated N)
    (cUnit : Continuous N N (fun s => op s G.top)) (z : S) :
    op z G.top = z := by
  apply closedEqualizer N N sep (markedStable C) (fun s => op s G.top) id cUnit (fun _ _ h => h) z
  intro U mem
  let seed : S × JoinPoint G := (z,⟨G.mark 0 0,G.mark 0 1,G.mark 0 1,G.step 0 0 (Nat.zero_lt_succ 0)⟩)
  obtain ⟨q,obs,uq⟩ := dense seed _ (projection seed U mem)
  obtain ⟨c,z',_,_,hz,_,first,_⟩ := obs
  refine ⟨q.1,?_,uq⟩
  change op q.1 G.top = q.1
  rw [first]
  exact rightUnitAtReading R c z' hz

/-- Event monotonicity follows by splitting off the disjoint Boolean remainder.
The target order needs only nonnegativity of contributions on the retained range. -/
theorem eventMonotone {Ω : Type u} {K : Type v} {S : Type w} {Y : Type t}
    {G : Grid S} {op : S → S → S} (R : BooleanMeasurements Ω K G op)
    (A : OrderedAddition Y) (f : S → Y) (add : Additive G A f)
    (le : Y → Y → Prop) (contribution : ∀ x y, le (f x) (A.add (f x) (f y)))
    (c : K) (a b : Ω → Bool) (included : ∀ w, a w = true → b w = true) :
    le (f (R.read c a)) (f (R.read c b)) := by
  let rest := fun w => b w && !(a w)
  have disj : DisjointTests a rest := by
    intro w yes res
    have contra := and_right_true _ _ res
    rw [yes] at contra
    exact Bool.noConfusion contra
  have same := R.agrees c (fun w => a w || rest w) b (fun w => by
    dsimp [rest]
    cases h : a w with
    | false => cases b w <;> rfl
    | true => rw [included w h]; rfl)
  have sum := add (R.union c a rest disj)
  rw [same] at sum
  rw [sum]
  exact contribution _ _

#print axioms Edition.Probability.Grid
#print axioms Edition.Probability.OrderedAddition
#print axioms Edition.Probability.multiple
#print axioms Edition.Probability.multiple_cancel
#print axioms Edition.Probability.Additive
#print axioms Edition.Probability.bottomValue
#print axioms Edition.Probability.gridValue
#print axioms Edition.Probability.rigidOnMarks
#print axioms Edition.Probability.Neighborhoods
#print axioms Edition.Probability.Continuous
#print axioms Edition.Probability.DenseMarks
#print axioms Edition.Probability.Separated
#print axioms Edition.Probability.denseAgreement
#print axioms Edition.Probability.calibrationUnique
#print axioms Edition.Probability.productOnScale
#print axioms Edition.Probability.agreementAtClosure
#print axioms Edition.Probability.lowerCut
#print axioms Edition.Probability.lowerCutOrder
#print axioms Edition.Probability.lowerCutAtMark
#print axioms Edition.Probability.JoinPoint
#print axioms Edition.Probability.RationalJoin
#print axioms Edition.Probability.additiveFromRationalJoins
#print axioms Edition.Probability.finiteRowProportion
#print axioms Edition.Probability.LocatedUnitCut
#print axioms Edition.Probability.sourceCut
#print axioms Edition.Probability.CompleteMarks
#print axioms Edition.Probability.regraduate
#print axioms Edition.Probability.regraduate_le_mark
#print axioms Edition.Probability.regraduate_mono
#print axioms Edition.Probability.regraduate_mark
#print axioms Edition.Probability.regraduate_roundTrip
#print axioms Edition.Probability.regraduate_order_iff
#print axioms Edition.Probability.regraduate_additive
#print axioms Edition.Probability.principalCut
#print axioms Edition.Probability.upperBound
#print axioms Edition.Probability.cutLE
#print axioms Edition.Probability.principalCut_order
#print axioms Edition.Probability.cutSupremum
#print axioms Edition.Probability.MarkedOrder
#print axioms Edition.Probability.cutLE_refl
#print axioms Edition.Probability.cutLE_trans
#print axioms Edition.Probability.sourceCut_upperBound
#print axioms Edition.Probability.sourceCut_order
#print axioms Edition.Probability.regraduate_endpoints
#print axioms Edition.Probability.markedProduct
#print axioms Edition.Probability.DisjointTests
#print axioms Edition.Probability.BooleanMeasurements
#print axioms Edition.Probability.distributiveAtReading
#print axioms Edition.Probability.rightUnitAtReading
#print axioms Edition.Probability.ObservedJoin
#print axioms Edition.Probability.ClosedPredicate
#print axioms Edition.Probability.closedEqualizer
#print axioms Edition.Probability.distributiveFromReadings
#print axioms Edition.Probability.rightUnitFromReadings
#print axioms Edition.Probability.eventMonotone
end Edition.Probability
