set_option genInjectivity false
namespace Edition.CredalDetermination
universe u v w

def DN (p : Prop) : Prop := (p → False) → False

theorem dnExcluded (p : Prop) : DN (p ∨ ¬ p) :=
  fun refuse => refuse (Or.inr (fun hp => refuse (Or.inl hp)))

theorem dnBind {p q : Prop} (h : DN p) (f : p → DN q) : DN q :=
  fun nq => h (fun pp => f pp nq)

theorem dnPure {p : Prop} (h : p) : DN p :=
  fun no => no h

variable {A : Type u}


def dominates {P : Type v} {V : Type w}
    (allow : P → Prop) (val : A → P → V) (le lt : V → V → Prop) (b a : A) : Prop :=
  (∀ p, allow p → le (val a p) (val b p)) ∧
    ∃ p, allow p ∧ lt (val a p) (val b p)

theorem dominanceStrict {P : Type v} {V : Type w}
    (allow : P → Prop) (val : A → P → V) (le lt : V → V → Prop)
    (irrefl : ∀ x, ¬ lt x x)
    (leTrans : ∀ {x y z}, le x y → le y z → le x z)
    (ltLe : ∀ {x y z}, lt x y → le y z → lt x z) :
    (∀ a, ¬ dominates allow val le lt a a) ∧
      (∀ {a b c}, dominates allow val le lt c b → dominates allow val le lt b a →
        dominates allow val le lt c a) := by
  constructor
  · intro a h
    obtain ⟨p,_,small⟩ := h.2
    exact irrefl _ small
  · intro a b c cb ba
    obtain ⟨p,perm,small⟩ := ba.2
    exact ⟨fun z hz => leTrans (ba.1 z hz) (cb.1 z hz),
      ⟨p,perm,ltLe small (cb.1 p perm)⟩⟩

/-- Membership is the full retained answer: it neither ranks tied actions
nor supplies a positive witness against an arbitrary incompleteness. -/
def report (d : A → A → Prop) (xs : List A) (a : A) : Prop :=
  a ∈ xs ∧ ∀ b, b ∈ xs → ¬ d b a

theorem reportDetermined (d : A → A → Prop) (xs : List A)
    (R : A → Prop) (sound : ∀ a, R a → report d xs a)
    (complete : ∀ a, report d xs a → R a) :
    ∀ a, R a ↔ report d xs a := fun a => ⟨sound a, complete a⟩

/-- Nonmembership of a permitted action excludes the absence of a
dominating witness. It is not itself a positive d witness. -/
theorem outsideDoubleNegated (d : A → A → Prop) (xs : List A)
    {a : A} (ha : a ∈ xs) (out : ¬ report d xs a) :
    DN (∃ b, b ∈ xs ∧ d b a) :=
  fun no => out ⟨ha,fun b hb dom => no ⟨b,hb,dom⟩⟩

/-- Finiteness improves the strongest uniform existence consequence
without deciding any arbitrary dominance proposition. -/
theorem finiteReportDoubleNegated (d : A → A → Prop)
    (irrefl : ∀ a, ¬ d a a)
    (trans : ∀ {a b c}, d c b → d b a → d c a)
    (head : A) (tail : List A) :
    DN (∃ a, report d (head :: tail) a) := by
  induction tail generalizing head with
  | nil =>
    apply dnPure
    refine ⟨head, List.Mem.head _,fun b hb => ?_⟩
    cases hb with
    | head => exact irrefl head
    | tail _ h => cases h
  | cons first rest ih =>
    apply dnBind (ih first)
    intro tailResult
    obtain ⟨a,ha,undominated⟩ := tailResult
    apply dnBind (dnExcluded (d head a))
    intro comparison
    apply dnPure
    cases comparison with
    | inl improves =>
      refine ⟨head,List.Mem.head _,fun b hb => ?_⟩
      cases hb with
      | head => exact irrefl head
      | tail _ prior => exact fun x => undominated _ prior (trans x improves)
    | inr notImproves =>
      refine ⟨a,List.Mem.tail _ ha,fun b hb => ?_⟩
      cases hb with
      | head => exact notImproves
      | tail _ prior => exact undominated _ prior

/-- Once positive comparisons are extracted from certificates already in the
problem, exclusion is immediate. No new decision rule. -/
theorem exhibitedDominatesExcludes (d : A → A → Prop) (xs : List A)
    {a b : A} (hb : b ∈ xs) (dom : d b a) : ¬ report d xs a :=
  fun h => h.2 b hb dom

end Edition.CredalDetermination
#print axioms Edition.CredalDetermination.dominanceStrict
#print axioms Edition.CredalDetermination.reportDetermined
#print axioms Edition.CredalDetermination.outsideDoubleNegated
#print axioms Edition.CredalDetermination.finiteReportDoubleNegated
#print axioms Edition.CredalDetermination.exhibitedDominatesExcludes
