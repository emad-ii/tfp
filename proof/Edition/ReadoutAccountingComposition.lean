import Edition.OperationalReadout
import Edition.AccountingCode
import Edition.LogOrder

set_option genInjectivity false
namespace Edition.ReadoutAccountingComposition
open OperationalReadout Accounting
universe u v w
variable {E : Type u} {T : Type v} {S : Type w}
variable {B : Events E} {zero top : S} {join : S → S → S → Prop} {op : S → S → S}
variable {R : Raw (K := T) B zero top join op}

/-- A finite list of named disjoint cells whose union is the specified event. -/
inductive Partition {X : Type} (B : Events E) (cell : X → E) : List X → E → Prop
  | one (x : X) : Partition B cell [x] (cell x)
  | cons {xs a} (x : X) (tail : Partition B cell xs a) (dis : B.disjoint (cell x) a) :
    Partition B cell (x::xs) (B.union (cell x) a)

/-- An operational reading has a finite rational coordinate in each context.
Addition and multiplication are required only on the actual observed tuples.
The count unit may differ between a context and its refinement. -/
structure Scale (R : Raw (K := T) B zero top join op) where
  units : T → S → Nat
  null : ∀ c, units c zero = 0
  topPos : ∀ c, 0 < units c top
  live : ∀ c a, R.read c a ≠ zero → 0 < units c (R.read c a)
  add : ∀ c a b, join (R.read c a) (R.read c b) (R.read c (B.union a b)) →
    units c (R.read c (B.union a b)) = units c (R.read c a) + units c (R.read c b)
  mul : ∀ c a (h : R.read c a ≠ zero) b,
    let d := R.after c a h
    units c (op (R.read c a) (R.read d b)) * units d top =
      units c (R.read c a) * units d (R.read d b)

variable (s : Scale R) {X : Type} [DecidableEq X] (F : Alphabet X) (cell : X → E)

/-- The histogram is computed directly from raw readings in one context. -/
def row (c : T) : Hist X := ⟨s.units c top, fun i => s.units c (R.read c (cell i))⟩

omit [DecidableEq X] in
private theorem partitionSum (c : T) {xs : List X} {a : E} (part : Partition B cell xs a) :
    sumN xs (row s cell c).num = s.units c (R.read c a) := by
  induction part with
  | one x => exact Nat.add_zero _
  | cons x tail dis ih =>
    exact (congrArg (s.units c (R.read c (cell x)) + ·) ih).trans
      (s.add c _ _ (R.disjointRead c _ _ dis)).symm

theorem row_valid (cover : Partition B cell F.atoms B.top) (c : T) :
    Valid F (row s cell c) :=
  ⟨s.topPos c, (partitionSum s cell c cover).trans (congrArg (s.units c) (R.topRead c))⟩

abbrev Mark (R : Raw (K := T) B zero top join op) (c : T) := {z : E // R.read c z ≠ zero}

/-- The prior uses c, and every candidate uses the actual refinement of c. -/
def posterior (c : T) (z : Mark R c) : Hist X := row s cell (R.after c z.val z.property)

omit [DecidableEq X] in
/-- Multiplying the actual posterior cell probability by the refinement
probability reproduces the pre-refinement joint on each observed cell. -/
theorem posterior_joint (c : T) (z : Mark R c) (i : X) :
    s.units c (R.read c (B.meet z.val (cell i))) * (posterior s cell c z).den =
      s.units c (R.read c z.val) * (posterior s cell c z).num i := by
  rw [R.meetRead c z.val (cell i) z.property]
  exact s.mul c z.val z.property (cell i)

omit [DecidableEq X] in
theorem posterior_dominated (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (z : Mark R c) : Dom (posterior s cell c z) (row s cell c) := by
  intro i positive
  let d := R.after c z.val z.property
  have joint := posterior_joint s cell c z i
  have p : 0 < s.units c (R.read c (B.meet z.val (cell i))) * s.units d top :=
    joint.symm ▸ Nat.mul_pos (s.live c _ z.property) positive
  obtain ⟨r, dis, eq⟩ := B.decompose (right z.val i)
  have add := s.add c _ _ (R.disjointRead c _ _ dis)
  rw [eq] at add
  have left (a b : Nat) : 0 < a*b → 0 < a := by
    cases a with
    | zero => intro impossible; rw [Nat.zero_mul] at impossible; exact impossible
    | succ a => exact fun _ => Nat.zero_lt_succ _
  change 0 < s.units c (R.read c (cell i))
  rw [add]
  exact Nat.lt_of_lt_of_le (left _ _ p) (Nat.le_add_right _ _)

/-- The laws on the finite histogram grades used by the two imported accounting
theorems. The cost itself is the one function of the accounting theory. -/
structure GradeLaws {G : Type} (K : Additive G) (A : Theory K) where
  lt : G → G → Prop
  irrefl : ∀ g, ¬ lt g g
  asymm : ∀ {g h}, lt g h → ¬ lt h g
  growth : ∀ g d, lt K.zero d → lt g (K.add g d)
  positive : Positive A lt
  shift : ∀ a b c, lt a b ↔ lt (K.add a c) (K.add b c)

variable {G : Type} {K : Additive G} {A : Theory K} (L : GradeLaws K A)

/-- Rational lower threshold for the actual transition, in the theory's
half-atom unit. Its denominator is cleared using the actual candidate total. -/
def readingCut (q p : Hist X) (m n : Nat) : Prop :=
  L.lt (K.times (m*q.den) (atomScore A PointScore.Mass.half)) (K.times n (K.times q.den (A.cost q p)))

private theorem totalPositive {q : Hist X} (h : Valid F q) :
    0 < Optimization.sumMass F.atoms q.num :=
  ((AccountingCode.sum_agrees F.atoms q.num).trans h.2).symm ▸ h.1

theorem reading_iff_bit (q p : Hist X) (hq : Valid F q) (hp : Valid F p) (hs : Dom q p)
    (m n : Nat) :
    let qpos := totalPositive F hq
    let ppos := totalPositive F hp
    let finite := (Optimization.cost_finite_iff F.atoms q.num p.num qpos).mpr (fun i _ h => hs i h)
    readingCut L q p m n ↔ LogOrder.lowerCut (RationalKL.finiteValue F.atoms q.num p.num
      qpos ppos finite) m n := by
  intro qpos ppos finite
  have law := AccountingCode.transition_code_cut F K A L.lt L.irrefl L.asymm L.growth L.positive
    L.shift q p hq hp hs (m*q.den) n
  have digit := LogOrder.bracket_cut_iff (RationalKL.reciprocal F.atoms q.num p.num qpos ppos finite)
    (Optimization.sumMass F.atoms q.num) qpos m n
  apply law.trans
  rw [← (AccountingCode.sum_agrees F.atoms q.num).trans hq.2]
  exact digit.symm


theorem reading_order_iff (q r p : Hist X) (hq : Valid F q) (hr : Valid F r) (hp : Valid F p)
    (sq : Dom q p) (sr : Dom r p) :
    (∀ m n, readingCut L q p m n → readingCut L r p m n) ↔
      Optimization.perMassBelow F.atoms q.num r.num
        (Optimization.cost F.atoms q.num p.num) (Optimization.cost F.atoms r.num p.num) := by
  let finite (a : Hist X) (ha : Valid F a) (sa : Dom a p) :=
    (Optimization.cost_finite_iff F.atoms a.num p.num (totalPositive F ha)).mpr (fun i _ h => sa i h)
  have k := LogOrder.kl_order_iff F.atoms q.num r.num p.num (totalPositive F hq) (totalPositive F hr)
    (totalPositive F hp) (finite q hq sq) (finite r hr sr)
  apply Iff.trans _ k
  exact ⟨fun h m n t => (reading_iff_bit F L r p hr hp sr m n).mp
      (h m n ((reading_iff_bit F L q p hq hp sq m n).mpr t)),
    fun h m n t => (reading_iff_bit F L r p hr hp sr m n).mpr
      (h m n ((reading_iff_bit F L q p hq hp sq m n).mp t))⟩

/-- A report contains the observed mark exactly when no menu member has a
smaller normalized accounting reading. Ties retain all their marks. -/
def reported (c : T) (menu : List (Mark R c)) (z : Mark R c) : Prop :=
  z ∈ menu ∧ ∀ y, y ∈ menu → ∀ m n,
    readingCut L (posterior s cell c z) (row s cell c) m n →
    readingCut L (posterior s cell c y) (row s cell c) m n

def admissible (c : T) (menu : List (Mark R c)) (q : X → Nat) : Prop :=
  ∃ z, z ∈ menu ∧ (posterior s cell c z).num = q

/-- The optimizer on the image of the observed refinements is exactly the image
of the accounting report. The reverse implication recovers an actual menu
witness with the requested row, including on many-to-one observations. -/
theorem composed_report (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (menu : List (Mark R c)) (q : X → Nat) :
    (∃ z, reported s cell L c menu z ∧ (posterior s cell c z).num = q) ↔
    Optimization.NormalizedOpt F.atoms (row s cell c).num (admissible s cell c menu) q := by
  let v := row_valid s F cell cover
  let h (z : Mark R c) : Valid F (posterior s cell c z) := v (R.after c z.val z.property)
  let d := posterior_dominated s cell right c
  let t (z y : Mark R c) := reading_order_iff F L _ _ _ (h z) (h y) (v c) (d z) (d y)
  let f (z : Mark R c) := (Optimization.cost_finite_iff F.atoms (posterior s cell c z).num
    (row s cell c).num (totalPositive F (h z))).mpr (fun i _ hi => d z i hi)
  constructor
  · rintro ⟨z, ⟨mem, win⟩, rfl⟩
    exact ⟨⟨z, mem, rfl⟩, f z, fun _ ⟨y, hy, eq⟩ _ => eq ▸ (t z y).mp (win y hy)⟩
  · rintro ⟨⟨z, mem, rfl⟩, _, win⟩
    exact ⟨z, ⟨mem, fun y hy => (t z y).mpr (win _ ⟨y,hy,rfl⟩ (f y))⟩, rfl⟩

private theorem leastInCons {C : Type u} (le : C → C → Prop)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a) (a : C) (xs : List C) :
    ∃ v, v ∈ a::xs ∧ ∀ w, w ∈ a::xs → le v w := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a, .head _, ?_⟩
    intro w hw
    cases hw with
    | head => exact refl _
    | tail _ empty => cases empty
  | cons b bs ih =>
    obtain ⟨v, hv, hw⟩ := ih b
    rcases total a v with av | va
    · refine ⟨a, .head _, ?_⟩
      intro w incl
      cases incl with
      | head => exact refl a
      | tail _ rest => exact trans _ _ _ av (hw _ rest)
    · refine ⟨v, .tail a hv, ?_⟩
      intro w incl
      cases incl with
      | head => exact va
      | tail _ rest => exact hw _ rest

theorem report_attained (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (z : Mark R c) (rest : List (Mark R c)) :
    ∃ y, reported s cell L c (z::rest) y := by
  let v := row_valid s F cell cover
  let h (a : Mark R c) : Valid F (posterior s cell c a) := v (R.after c a.val a.property)
  let d := posterior_dominated s cell right c
  let le (a b : Mark R c) := ∀ m n,
    readingCut L (posterior s cell c a) (row s cell c) m n →
    readingCut L (posterior s cell c b) (row s cell c) m n
  apply leastInCons le (fun _ _ _ h => h) (fun _ _ _ ab bc m n h => bc m n (ab m n h)) _ z rest
  intro a b
  have ab := reading_order_iff F L _ _ _ (h a) (h b) (v c) (d a) (d b)
  have ba := reading_order_iff F L _ _ _ (h b) (h a) (v c) (d b) (d a)
  exact (Nat.le_total _ _).elim (fun h => Or.inl (ab.mpr h)) (fun h => Or.inr (ba.mpr h))

omit [DecidableEq X] in
/-- Distinct observational labels may have the same posterior. Reporting all
minima includes every such menu member, even when only one witness is needed. -/
theorem tie_retained (c : T) (menu : List (Mark R c)) {z y : Mark R c} (hy : y ∈ menu)
    (same : posterior s cell c z = posterior s cell c y)
    (win : reported s cell L c menu z) : reported s cell L c menu y :=
  ⟨hy, fun w hw m n hit => win.2 w hw m n (same.symm ▸ hit)⟩

theorem listed_iff_opt (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (menu : List (Mark R c)) {z : Mark R c} (hz : z ∈ menu) :
    reported s cell L c menu z ↔ Optimization.NormalizedOpt F.atoms (row s cell c).num
      (admissible s cell c menu) (posterior s cell c z).num := by
  refine ⟨fun win => (composed_report s F cell L cover right c menu _).mp ⟨z,win,rfl⟩,?_⟩
  intro optimal
  refine ⟨hz, fun y hy => ?_⟩
  let v := row_valid s F cell cover
  let h (a : Mark R c) : Valid F (posterior s cell c a) := v (R.after c a.val a.property)
  let d := posterior_dominated s cell right c
  have finite := (Optimization.cost_finite_iff F.atoms (posterior s cell c y).num (row s cell c).num
    (totalPositive F (h y))).mpr (fun i _ hi => d y i hi)
  exact (reading_order_iff F L _ _ _ (h z) (h y) (v c) (d z) (d y)).mpr
    (optimal.2.2 _ ⟨y,hy,rfl⟩ finite)

/-- Two actual reports of the same normalized posterior tie, even with
different count units and distinct observational labels. -/
theorem same_law_ties (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (menu : List (Mark R c)) {z y : Mark R c} (hz : z ∈ menu) (hy : y ∈ menu)
    (same : Same (posterior s cell c z) (posterior s cell c y)) :
    reported s cell L c menu z ↔ reported s cell L c menu y := by
  let q := posterior s cell c z
  let r := posterior s cell c y
  have v := row_valid s F cell cover
  have vq : Valid F q := v _
  have vr : Valid F r := v _
  have norms : Optimization.sameLaw F.atoms q.num r.num := by
    refine ⟨totalPositive F vq, totalPositive F vr, fun i _ => ?_⟩
    rw [(AccountingCode.sum_agrees F.atoms q.num).trans vq.2,
      (AccountingCode.sum_agrees F.atoms r.num).trans vr.2,
      Nat.mul_comm r.den, Nat.mul_comm q.den]
    exact same i
  have gates : admissible s cell c menu q.num ↔ admissible s cell c menu r.num :=
    ⟨fun _ => ⟨y,hy,rfl⟩,fun _ => ⟨z,hz,rfl⟩⟩
  exact (listed_iff_opt s F cell L cover right c menu hz).trans
    ((Optimization.normalized_opt_same_law _ _ _ _ _ norms gates).trans
      (listed_iff_opt s F cell L cover right c menu hy).symm)

/-- When the original measured prior is uniform on this partition, the
same report maximizes the integer encoding of normalized Shannon entropy. -/
theorem composed_shannon (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (menu : List (Mark R c)) (q : X → Nat)
    (flat : ∀ i, i ∈ F.atoms → F.atoms.length * s.units c (R.read c (cell i)) = s.units c top) :
    (∃ z, reported s cell L c menu z ∧ (posterior s cell c z).num = q) ↔
      Optimization.NormalizedMax F.atoms (admissible s cell c menu) q := by
  let v := row_valid s F cell cover
  have nonempty {xs : List X} {a} (p : Partition B cell xs a) : 0 < xs.length := by
    cases p with
    | one => exact Nat.zero_lt_one
    | cons => exact Nat.zero_lt_succ _
  have count := Optimization.counting_reference_total F.atoms
  have same : Optimization.sameLaw F.atoms (row s cell c).num (fun _ => 1) := by
    refine ⟨totalPositive F (v c), count.symm ▸ nonempty cover, fun i hi => ?_⟩
    rw [count, Nat.mul_one, (AccountingCode.sum_agrees F.atoms _).trans (v c).2]
    exact flat i hi
  have positive : ∀ r, admissible s cell c menu r → 0 < Optimization.sumMass F.atoms r := by
    rintro _ ⟨z,_,rfl⟩
    exact totalPositive F (v (R.after c z.val z.property))
  exact (composed_report s F cell L cover right c menu q).trans
    ((Optimization.normalized_opt_same_reference _ _ _ q _ same).trans
      (Optimization.normalized_counting_opt_iff _ _ q positive (nonempty cover)))

/-- An actual KL bit value, constructed from two contexts of this reader.
No abstract accounting world is needed to compute the bracket stream. -/
def observedValue (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i)) (c : T) (z : Mark R c) :
    RationalKL.BitValue :=
  let v := row_valid s F cell cover
  let pos := totalPositive F (v (R.after c z.val z.property))
  let dom := posterior_dominated s cell right c z
  RationalKL.finiteValue F.atoms (posterior s cell c z).num (row s cell c).num
    pos (totalPositive F (v c)) ((Optimization.cost_finite_iff _ _ _ pos).mpr (fun i _ h => dom i h))

theorem bits_report (cover : Partition B cell F.atoms B.top)
    (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))
    (c : T) (menu : List (Mark R c)) (q : X → Nat) :
    (∃ z, z ∈ menu ∧ (posterior s cell c z).num = q ∧
      ∀ y, y ∈ menu → ∀ m n,
        LogOrder.lowerCut (observedValue s F cell cover right c z) m n →
        LogOrder.lowerCut (observedValue s F cell cover right c y) m n) ↔
      Optimization.NormalizedOpt F.atoms (row s cell c).num (admissible s cell c menu) q := by
  let v := row_valid s F cell cover
  let positive : ∀ r, admissible s cell c menu r → 0 < Optimization.sumMass F.atoms r := by
    rintro _ ⟨z,_,rfl⟩
    exact totalPositive F (v (R.after c z.val z.property))
  apply Iff.trans _ (LogOrder.normalized_opt_iff F.atoms _ (totalPositive F (v c)) _ positive q).symm
  constructor
  · rintro ⟨z,hz,rfl,win⟩
    have dom := posterior_dominated s cell right c z
    have finite := (Optimization.cost_finite_iff F.atoms (posterior s cell c z).num
      (row s cell c).num (totalPositive F (v _))).mpr (fun i _ h => dom i h)
    exact ⟨⟨z,hz,rfl⟩, finite, fun _ ⟨y,hy,eq⟩ _ => by cases eq; exact win y hy⟩
  · rintro ⟨⟨z,hz,rfl⟩,_,win⟩
    refine ⟨z,hz,rfl,fun y hy => ?_⟩
    have dom := posterior_dominated s cell right c y
    have finite := (Optimization.cost_finite_iff F.atoms (posterior s cell c y).num
      (row s cell c).num (totalPositive F (v _))).mpr (fun i _ h => dom i h)
    exact win _ ⟨y,hy,rfl⟩ finite

end Edition.ReadoutAccountingComposition

#print axioms Edition.ReadoutAccountingComposition.posterior_joint
#print axioms Edition.ReadoutAccountingComposition.posterior_dominated
#print axioms Edition.ReadoutAccountingComposition.reading_iff_bit
#print axioms Edition.ReadoutAccountingComposition.composed_report
#print axioms Edition.ReadoutAccountingComposition.report_attained
#print axioms Edition.ReadoutAccountingComposition.same_law_ties
#print axioms Edition.ReadoutAccountingComposition.composed_shannon
#print axioms Edition.ReadoutAccountingComposition.bits_report
