import Edition.MeasuredEntropy

set_option genInjectivity false

namespace Edition.MeasuredMenu

open FilterReal (Cut Probe Fraction)
open MeasuredEntropy (Same)

/-- Ordinary weak order on located reals, expressed on their lower rays. -/
def LE (a b : Cut) : Prop := ∀ p, a.lower p → b.lower p

/-- Strict separation is observed by a rational between the two cuts. -/
def LT (a b : Cut) : Prop := ∃ p, a.upper p ∧ b.lower p

theorem le_iff_no_reverse (a b : Cut) : LE a b ↔ ¬ LT b a := by
  constructor
  · intro h ⟨p,bp,ap⟩
    have impossible := b.separated (h p ap) bp
    exact Probe.asymmetric impossible impossible
  · intro h p hp
    obtain ⟨q,pq,aq⟩ := (a.lowerRounded p).mp hp
    exact (b.located pq).elim id (fun bq => False.elim (h ⟨q,bq,aq⟩))

private theorem upper_reverse {a b : Cut} (ab : LE a b) (p : Probe) (bp : b.upper p) : a.upper p := by
  obtain ⟨q,qp,bq⟩ := (b.upperRounded p).mp bp
  exact (a.located qp).elim (fun aq => False.elim ((le_iff_no_reverse a b).mp ab ⟨q,bq,aq⟩)) id

theorem same_iff (a b : Cut) : Same a b ↔ LE a b ∧ LE b a := by
  constructor
  · intro h
    exact ⟨fun p => ((h p).1).mp,fun p => ((h p).1).mpr⟩
  · rintro ⟨ab,ba⟩ p
    exact ⟨⟨ab p,ba p⟩,⟨upper_reverse ba p,upper_reverse ab p⟩⟩

private theorem weak_total_nn (a b : Cut) : ¬ ¬ (LE a b ∨ LE b a) := by
  intro no
  apply no
  apply Or.inl
  apply (le_iff_no_reverse a b).mpr
  rintro ⟨p,bp,ap⟩
  apply no
  apply Or.inr
  apply (le_iff_no_reverse b a).mpr
  rintro ⟨q,aq,bq⟩
  exact Probe.asymmetric (a.separated ap aq) (b.separated bq bp)

private def strictDecision (p q : Probe) : Decidable (p.lt q) := by
  cases p <;> cases q
  · exact Nat.decLt _ _
  · exact isTrue True.intro
  · exact isFalse id
  · exact Nat.decLt _ _

private theorem weak_strict {p q r : Probe} (h : ¬ p.lt q) (gap : p.lt r) : q.lt r := by
  cases p <;> cases q <;> cases r
  · exact Fraction.lt_le gap (Nat.le_of_not_gt h)
  · trivial
  · exact False.elim (h True.intro)
  · exact False.elim (h True.intro)
  · exact False.elim gap
  · trivial
  · exact False.elim gap
  · exact Fraction.le_lt (Nat.le_of_not_gt h) gap

private theorem lower_down (a : Cut) {p q : Probe} (pq : ¬ p.lt q) (hp : a.lower p) : a.lower q := by
  obtain ⟨r,pr,hr⟩ := (a.lowerRounded p).mp hp
  exact (a.lowerRounded q).mpr ⟨r,weak_strict pq pr,hr⟩

/-- The minimum value of two located reals can be built even when
choosing which argument realizes it requires more information. -/
def meet (a b : Cut) : Cut where
  lower p := a.lower p ∧ b.lower p
  upper p := a.upper p ∨ b.upper p
  hasLower := by
    obtain ⟨p,ap⟩ := a.hasLower
    obtain ⟨q,bq⟩ := b.hasLower
    cases strictDecision p q with
    | isTrue h => exact ⟨p,ap,(b.lowerRounded p).mpr ⟨q,h,bq⟩⟩
    | isFalse h => exact ⟨q,lower_down a h ap,bq⟩
  hasUpper := by
    obtain ⟨p,ap⟩ := a.hasUpper
    exact ⟨p,Or.inl ap⟩
  lowerRounded p := by
    constructor
    · rintro ⟨ap,bp⟩
      obtain ⟨r,pr,ar⟩ := (a.lowerRounded p).mp ap
      obtain ⟨s,ps,bs⟩ := (b.lowerRounded p).mp bp
      cases strictDecision r s with
      | isTrue h => exact ⟨r,pr,ar,(b.lowerRounded r).mpr ⟨s,h,bs⟩⟩
      | isFalse h => exact ⟨s,ps,lower_down a h ar,bs⟩
    · rintro ⟨q,pq,aq,bq⟩
      exact ⟨(a.lowerRounded p).mpr ⟨q,pq,aq⟩,(b.lowerRounded p).mpr ⟨q,pq,bq⟩⟩
  upperRounded p := by
    constructor
    · intro h
      cases h with
      | inl ap =>
        obtain ⟨r,rp,hr⟩ := (a.upperRounded p).mp ap
        exact ⟨r,rp,Or.inl hr⟩
      | inr bp =>
        obtain ⟨r,rp,hr⟩ := (b.upperRounded p).mp bp
        exact ⟨r,rp,Or.inr hr⟩
    · rintro ⟨q,qp,h⟩
      exact h.elim (fun aq => Or.inl ((a.upperRounded p).mpr ⟨q,qp,aq⟩))
        (fun bq => Or.inr ((b.upperRounded p).mpr ⟨q,qp,bq⟩))
  separated := by
    intro _ _ hp hq
    exact hq.elim (a.separated hp.1) (b.separated hp.2)
  located := by
    intro _ _ pq
    exact (a.located pq).elim (fun ap => (b.located pq).elim
      (fun bp => Or.inl ⟨ap,bp⟩) (fun bq => Or.inr (Or.inr bq))) (fun aq => Or.inr (Or.inl aq))

universe u v w
variable {Y : Type u}

/-- A nonempty finite menu given by a head and remaining entries. -/
def least (v : Y → Cut) (head : Y) : List Y → Cut
  | [] => v head
  | next :: rest => meet (v head) (least v next rest)

theorem least_lower (v : Y → Cut) (head : Y) (rest : List Y) (p : Probe) :
    (least v head rest).lower p ↔ ∀ j, j ∈ head::rest → (v j).lower p := by
  induction rest generalizing head with
  | nil =>
    constructor
    · intro hp j h
      cases h with
      | head => exact hp
      | tail _ hj => exact nomatch hj
    · exact fun h => h _ (.head _)
  | cons next rest ih =>
    constructor
    · intro ⟨hp,tail⟩ j h
      cases h with
      | head => exact hp
      | tail _ hj => exact (ih next).mp tail j hj
    · intro all
      exact ⟨all _ (.head _),(ih next).mpr (fun j hj => all j (.tail _ hj))⟩

def IsMin (v : Y → Cut) (menu : List Y) (j : Y) : Prop :=
  j∈menu ∧ ∀ k, k∈menu → LE (v j) (v k)

theorem min_iff_same (v : Y → Cut) (head : Y) (rest : List Y) (j : Y) :
    IsMin v (head::rest) j ↔ j∈head::rest ∧ Same (v j) (least v head rest) := by
  constructor
  · rintro ⟨mem,best⟩
    exact ⟨mem,(same_iff _ _).mpr ⟨fun p jp => (least_lower _ _ _ _).mpr (fun k hk => best k hk p jp),
      fun p hp => (least_lower _ _ _ _).mp hp j mem⟩⟩
  · rintro ⟨mem,same⟩
    exact ⟨mem,fun k hk p jp => (least_lower _ _ _ _).mp ((same p).1.mp jp) k hk⟩

theorem attainment_nn (v : Y → Cut) (head : Y) (rest : List Y) : ¬ ¬ ∃ j, IsMin v (head::rest) j := by
  induction rest generalizing head with
  | nil =>
    intro no
    apply no
    refine ⟨head,.head _,?_⟩
    intro k hk
    cases hk with
    | head => exact fun _ h => h
    | tail _ h => exact nomatch h
  | cons next rest ih =>
    intro no
    apply ih next
    rintro ⟨j,mem,best⟩
    apply weak_total_nn (v head) (v j)
    intro order
    apply no
    cases order with
    | inl hj =>
      refine ⟨head,.head _,?_⟩
      intro k hk
      cases hk with
      | head => exact fun _ h => h
      | tail _ h => exact fun p hp => best k h p (hj p hp)
    | inr jh =>
      refine ⟨j,.tail _ mem,?_⟩
      intro k hk
      cases hk with
      | head => exact jh
      | tail _ h => exact best k h

open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition Mark)

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (J : PresentedJoin.LocalLaws C)
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (cell : X → E)
variable (cover : Partition B cell A.atoms B.top) (c : K)
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))

/-- A genuine accessible update of the fixed prior, with strictly positive
readings after that update on the very same partition. -/
abbrev Candidate := {z : Mark R c // ∀ i, i∈A.atoms →
  C.lt G.bottom (R.read (R.after c z.val z.property) (cell i))}

variable (z : Candidate C R A cell c)

def actual := MeasuredEntropy.value C O R J A cell cover c z.val z.property live

/-- A primitive histogram margin cleared on some joint observation window
for this candidate's actual before and after readings. -/
def Margin (p : Fraction) : Prop :=
  ∃ r : Fraction, p.lt r ∧ ∃ W : MeasuredEntropy.Windows C R A cell c z.val,
    ∀ a : HistogramFilter.Sample A.atoms, HistogramFilter.accepts C A.atoms W a →
      r.lt (MeasuredEntropy.digit A a)

variable (menu : List (Candidate C R A cell c))

/-- The finite-menu optimizer report is determined entirely by primitive
finite histogram tests. Every nonnegative rational margin cleared by the
reported update must also be cleared by every admissible menu entry. -/
theorem optimizer_iff :
    IsMin (actual C O R J A cell cover c live) menu z ↔
      z∈menu ∧ ∀ k, k∈menu → ∀ p, Margin C R A cell c z p → Margin C R A cell c k p := by
  constructor
  · rintro ⟨mem,best⟩
    refine ⟨mem,fun k hk p hp => ?_⟩
    exact (MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p).mp
      (best k hk _ ((MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).mpr hp))
  · rintro ⟨mem,margins⟩
    refine ⟨mem,fun k hk p hp => ?_⟩
    cases p with
    | negative => exact True.intro
    | nonnegative p =>
      exact (MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p).mpr
        (margins k hk p ((MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).mp hp))

theorem least_margin (head : Candidate C R A cell c) (p : Fraction) :
    (least (actual C O R J A cell cover c live) head menu).lower (.nonnegative p) ↔
      ∀ k, k∈head::menu → Margin C R A cell c k p := by
  constructor
  · intro hit k hk
    exact (MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p).mp
      ((least_lower _ _ _ _).mp hit k hk)
  · intro hit
    exact (least_lower _ _ _ _).mpr (fun k hk =>
      (MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p).mpr (hit k hk))

include O J cover live in
theorem optimizer_attainment_nn (head : Candidate C R A cell c) :
    ¬ ¬ ∃ z, z∈head::menu ∧ ∀ k, k∈head::menu → ∀ p,
      Margin C R A cell c z p → Margin C R A cell c k p := by
  intro no
  exact (attainment_nn (actual C O R J A cell cover c live) head menu)
    (fun ⟨z,h⟩ => no ⟨z,(optimizer_iff C O R J A cell cover c live z (head::menu)).mp h⟩)


/-- Positive attainment for a two-entry menu is equivalent to identifying
at least one direction of weak comparison for this pair. Locatedness only
tests strict rational gaps. -/
theorem two_attained_iff (v : Y → Cut) (i j : Y) :
    (∃ k, IsMin v [i,j] k) ↔ LE (v i) (v j) ∨ LE (v j) (v i) := by
  constructor
  · rintro ⟨k,mem,best⟩
    cases mem with
    | head => exact Or.inl (best _ (.tail _ (.head _)))
    | tail _ h =>
      cases h with
      | head => exact Or.inr (best _ (.head _))
      | tail _ bad => exact nomatch bad
  · intro order
    cases order with
    | inl ij =>
      refine ⟨i,.head _,?_⟩
      intro k hk
      cases hk with
      | head => exact fun _ h => h
      | tail _ h =>
        cases h with
        | head => exact ij
        | tail _ bad => exact nomatch bad
    | inr ji =>
      refine ⟨j,.tail _ (.head _),?_⟩
      intro k hk
      cases hk with
      | head => exact ji
      | tail _ h =>
        cases h with
        | head => exact fun _ h => h
        | tail _ bad => exact nomatch bad

/-- Strict upper margin with its own finite histogram observation window. -/
def UpperMargin (p : Fraction) : Prop :=
  ∃ r : Fraction, r.lt p ∧ ∃ W : MeasuredEntropy.Windows C R A cell c z.val,
    ∀ a : HistogramFilter.Sample A.atoms, HistogramFilter.accepts C A.atoms W a →
      (MeasuredEntropy.digit A a).lt r

theorem upper_margin_iff (p : Fraction) :
    (actual C O R J A cell cover c live z).upper (.nonnegative p) ↔ UpperMargin C R A cell c z p := by
  constructor
  · rintro ⟨q,qp,W,all⟩
    obtain ⟨r,qr,rp⟩ := Fraction.between qp
    exact ⟨r,rp,W,fun a ha => Fraction.le_lt (all _ ⟨a,ha,rfl⟩) qr⟩
  · rintro ⟨r,rp,W,all⟩
    refine ⟨r,rp,W,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact Nat.le_of_lt (all a ha)

/-- A strict defeat is witnessed by separated observable margins around
one rational threshold, in panels of the two actual measured updates. -/
theorem defeat_iff (k : Candidate C R A cell c) :
    LT (actual C O R J A cell cover c live k) (actual C O R J A cell cover c live z) ↔
      ∃ p, UpperMargin C R A cell c k p ∧ Margin C R A cell c z p := by
  constructor
  · rintro ⟨p,kp,zp⟩
    cases p with
    | negative => exact False.elim kp
    | nonnegative p =>
      exact ⟨p,(upper_margin_iff C O R J A cell cover c live k p).mp kp,
        (MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).mp zp⟩
  · rintro ⟨p,kp,zp⟩
    exact ⟨.nonnegative p,(upper_margin_iff C O R J A cell cover c live k p).mpr kp,
      (MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).mpr zp⟩

theorem optimizer_no_defeat_iff :
    IsMin (actual C O R J A cell cover c live) menu z ↔
      z∈menu ∧ ¬ ∃ k, k∈menu ∧ ∃ p, UpperMargin C R A cell c k p ∧ Margin C R A cell c z p := by
  constructor
  · rintro ⟨mem,best⟩
    exact ⟨mem,fun ⟨k,hk,defeat⟩ => (le_iff_no_reverse _ _).mp (best k hk)
      ((defeat_iff C O R J A cell cover c live z k).mpr defeat)⟩
  · rintro ⟨mem,free⟩
    refine ⟨mem,fun k hk => (le_iff_no_reverse _ _).mpr (fun h => ?_)⟩
    exact free ⟨k,hk,(defeat_iff C O R J A cell cover c live z k).mp h⟩

theorem tied_iff (k : Candidate C R A cell c) :
    Same (actual C O R J A cell cover c live z) (actual C O R J A cell cover c live k) ↔
      ∀ p, Margin C R A cell c z p ↔ Margin C R A cell c k p := by
  constructor
  · intro eq p
    exact (MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).symm.trans
      (((eq (.nonnegative p)).1).trans (MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p))
  · intro eq
    apply (same_iff _ _).mpr
    constructor
    · intro p hp
      cases p with
      | negative => exact True.intro
      | nonnegative p =>
        exact (MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p).mpr
          ((eq p).mp ((MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).mp hp))
    · intro p hp
      cases p with
      | negative => exact True.intro
      | nonnegative p =>
        exact (MeasuredEntropy.lower_iff C O R J A cell cover c z.val z.property live p).mpr
          ((eq p).mpr ((MeasuredEntropy.lower_iff C O R J A cell cover c k.val k.property live p).mp hp))

end Edition.MeasuredMenu

#print axioms Edition.MeasuredMenu.LE
#print axioms Edition.MeasuredMenu.LT
#print axioms Edition.MeasuredMenu.le_iff_no_reverse
#print axioms Edition.MeasuredMenu.same_iff
#print axioms Edition.MeasuredMenu.meet
#print axioms Edition.MeasuredMenu.least
#print axioms Edition.MeasuredMenu.least_lower
#print axioms Edition.MeasuredMenu.IsMin
#print axioms Edition.MeasuredMenu.min_iff_same
#print axioms Edition.MeasuredMenu.attainment_nn
#print axioms Edition.MeasuredMenu.Candidate
#print axioms Edition.MeasuredMenu.actual
#print axioms Edition.MeasuredMenu.Margin
#print axioms Edition.MeasuredMenu.optimizer_iff
#print axioms Edition.MeasuredMenu.least_margin
#print axioms Edition.MeasuredMenu.optimizer_attainment_nn
#print axioms Edition.MeasuredMenu.two_attained_iff
#print axioms Edition.MeasuredMenu.UpperMargin
#print axioms Edition.MeasuredMenu.upper_margin_iff
#print axioms Edition.MeasuredMenu.defeat_iff
#print axioms Edition.MeasuredMenu.optimizer_no_defeat_iff
#print axioms Edition.MeasuredMenu.tied_iff
