import Init

set_option genInjectivity false

namespace Edition.Order

universe u v

def Best {X : Type u} {K : Type v} (le : K → K → Prop) (D : X → Prop)
    (f : X → K) (x : X) : Prop := D x ∧ ∀ y, D y → le (f x) (f y)

/-- The negative weak order induced by strict comparison. -/
def weak {K : Type v} (lt : K → K → Prop) (a b : K) : Prop := ¬ lt b a

theorem best_iff_no_cheaper {X : Type u} {K : Type v} (lt : K → K → Prop)
    (D : X → Prop) (f : X → K) (x : X) :
    Best (weak lt) D f x ↔ D x ∧ ¬ ∃ y, D y ∧ lt (f y) (f x) :=
  ⟨fun ⟨hx,min⟩ => ⟨hx,fun ⟨y,hy,h⟩ => min y hy h⟩,
   fun ⟨hx,absent⟩ => ⟨hx,fun y hy h => absent ⟨y,hy,h⟩⟩⟩

/-- With a decidable linear score the native weak order has this reading. -/
theorem best_nat {X : Type u} (D : X → Prop) (f : X → Nat) (x : X) :
    Best (· ≤ ·) D f x ↔ D x ∧ ¬ ∃ y, D y ∧ f y < f x :=
  ⟨fun ⟨hx,min⟩ => ⟨hx, fun ⟨y,hy,h⟩ => Nat.not_lt_of_ge (min y hy) h⟩,
   fun ⟨hx,absent⟩ => ⟨hx, fun y hy => Nat.le_of_not_gt (fun h => absent ⟨y,hy,h⟩)⟩⟩

/-- GLB of the score image unfolded at representatives. No existence of
a limiting value or attainment is part of this definition. -/
def GLB {X : Type u} {K : Type v} (le : K → K → Prop) (D : X → Prop)
    (f : X → K) (b : K) : Prop :=
  (∀ y, D y → le b (f y)) ∧ ∀ a, (∀ y, D y → le a (f y)) → le a b

theorem all_attainments {X : Type u} {K : Type v} (le : K → K → Prop)
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (D : X → Prop) (f : X → K) (b : K) (greatestLowerBound : GLB le D f b) (x : X) :
    Best le D f x ↔ D x ∧ f x = b := by
  constructor
  · intro ⟨hx,min⟩
    exact ⟨hx,antisymm (greatestLowerBound.2 (f x) min) (greatestLowerBound.1 x hx)⟩
  · intro ⟨hx,e⟩
    exact ⟨hx,fun y hy => e ▸ greatestLowerBound.1 y hy⟩

def StableEq (H : Type u) : Prop := ∀ x h : H, (¬ ¬ x = h) → x = h

/-- The ordinary pointwise laws for strict, trichotomous ordered scores. -/
structure Score (K : Type v) where
  le : K → K → Prop
  lt : K → K → Prop
  refl : ∀ x, le x x
  ltLe : ∀ {x y}, lt x y → le x y
  ltNotGe : ∀ {x y}, lt x y → ¬ le y x
  trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x

theorem score_weak {K : Type v} (s : Score K) (x y : K) :
    s.le x y ↔ weak s.lt x y := by
  constructor
  · intro le lt
    exact s.ltNotGe lt le
  · intro absent
    cases s.trichotomy x y with
    | inl h => exact s.ltLe h
    | inr h => exact h.elim (fun eq => eq ▸ s.refl x) (fun lt => (absent lt).elim)

theorem ordered_best {X : Type u} {K : Type v} (s : Score K)
    (D : X → Prop) (f : X → K) (x : X) :
    Best s.le D f x ↔ D x ∧ ¬ ∃ y, D y ∧ s.lt (f y) (f x) :=
  ⟨fun ⟨hx,min⟩ => (best_iff_no_cheaper s.lt D f x).mp
      ⟨hx,fun y hy => (score_weak s _ _).mp (min y hy)⟩,
   fun h => ⟨h.1, fun y hy => (score_weak s _ _).mpr
      (((best_iff_no_cheaper s.lt D f x).mpr h).2 y hy)⟩⟩

theorem strict_selection {H : Type u} {K : Type v} (s : Score K) (stable : StableEq H)
    (D : H → Prop) (f : H → K) (h : H) :
    (∀ x, Best s.le D f x ↔ x = h) ↔ D h ∧ ∀ x, D x → x ≠ h → s.lt (f h) (f x) := by
  constructor
  · intro singleton
    have min := (singleton h).mpr rfl
    refine ⟨min.1,?_⟩
    intro x hx ne
    cases s.trichotomy (f h) (f x) with
    | inl hlt => exact hlt
    | inr rest =>
      cases rest with
      | inl e =>
        exact (ne ((singleton x).mp ⟨hx, fun y hy => e ▸ min.2 y hy⟩)).elim
      | inr hlt => exact (s.ltNotGe hlt (min.2 x hx)).elim
  · intro ⟨hh,strict⟩
    have min : Best s.le D f h := by
      refine ⟨hh,?_⟩
      intro x hx
      cases s.trichotomy (f h) (f x) with
      | inl lt => exact s.ltLe lt
      | inr rest =>
        cases rest with
        | inl e => exact e ▸ s.refl (f h)
        | inr lt =>
          have ne : x ≠ h := fun e => s.ltNotGe (e ▸ lt) (s.refl _)
          exact (s.ltNotGe lt (s.ltLe (strict x hx ne))).elim
    intro x
    exact ⟨fun xbest => stable x h (fun ne => s.ltNotGe (strict x xbest.1 ne) (xbest.2 h hh)),
      fun e => e ▸ min⟩

def naturalScore : Score Nat where
  le := (· ≤ ·)
  lt := (· < ·)
  refl := Nat.le_refl
  ltLe := Nat.le_of_lt
  ltNotGe := Nat.not_le_of_gt
  trichotomy := Nat.lt_trichotomy

def NatSelection (H : Type u) : Prop :=
  ∀ (D : H → Prop) (f : H → Nat) (h : H),
    (∀ x, Best (· ≤ ·) D f x ↔ x = h) ↔
      D h ∧ ∀ x, D x → x ≠ h → f h < f x

theorem selection_iff_stable_eq (H : Type u) : NatSelection H ↔ StableEq H := by
  constructor
  · intro all x h nn
    let D (y : H) := y = x ∨ y = h
    have strict : D h ∧ ∀ y, D y → y ≠ h → (0 : Nat) < 0 :=
      ⟨Or.inr rfl, fun _ hy ne => hy.elim
        (fun e => (nn (fun xh => ne (e.trans xh))).elim) (fun e => (ne e).elim)⟩
    have only := (all D (fun _ => 0) h).mpr strict
    exact (only x).mp ⟨Or.inl rfl,fun _ _ => Nat.le_refl 0⟩
  · intro stable D f h
    exact strict_selection naturalScore stable D f h

/-- Code letters have lengths 1 and 2 under the two named presentations. -/
def codeLength (r h : Bool) : Nat := if h = r then 1 else 2

theorem reversal_of_language (r h : Bool) :
    Best (· ≤ ·) (fun _ => True) (codeLength r) h ↔ h = r := by
  apply (strict_selection naturalScore (fun x y nn => Decidable.byContradiction nn)
    (fun _ => True) (codeLength r) r).mpr _ h
  refine ⟨True.intro,?_⟩
  intro x _ ne
  unfold codeLength
  rw [ite_eq_left rfl, ite_eq_right ne]
  exact Nat.le_refl 2

/-- The only order assumption is preservation of strict comparison by a
common translation. The other fields are the abelian group laws. -/
structure AddScore (K : Type v) where
  zero : K
  add : K → K → K
  neg : K → K
  lt : K → K → Prop
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  unit : ∀ x, add x zero = x
  cancel : ∀ x, add x (neg x) = zero
  mono : ∀ {x y}, lt x y → ∀ z, lt (add x z) (add y z)

namespace AddScore
variable {K : Type v} (s : AddScore K)
def sub (x y : K) : K := s.add x (s.neg y)

theorem add_sub (x y : K) : s.sub (s.add x y) y = x :=
  (s.assoc _ _ _).trans ((congrArg (s.add x) (s.cancel y)).trans (s.unit x))

theorem sub_add (x y : K) : s.add (s.sub x y) y = x :=
  (s.assoc _ _ _).trans ((congrArg (s.add x) ((s.comm _ _).trans (s.cancel y))).trans (s.unit x))

/-- Translate to a shared side of the comparison. -/
theorem lt_sub (x y z : K) : s.lt x (s.sub y z) ↔ s.lt (s.add x z) y := by
  constructor
  · intro h
    have k := s.mono h z
    exact s.sub_add y z ▸ k
  · intro h
    have k := s.mono h (s.neg z)
    exact s.add_sub x z ▸ k

theorem sub_lt (x y z : K) : s.lt (s.sub y z) x ↔ s.lt y (s.add x z) := by
  constructor
  · intro h
    have k := s.mono h z
    exact s.sub_add y z ▸ k
  · intro h
    have k := s.mono h (s.neg z)
    exact s.add_sub x z ▸ k

theorem sub_eq (x y z : K) : s.sub y z = x ↔ y = s.add x z :=
  ⟨fun e => (s.sub_add y z).symm.trans (congrArg (fun a => s.add a z) e),
   fun e => (congrArg (fun a => s.sub a z) e).trans (s.add_sub x z)⟩

theorem inquiry_price (v₀ v₁ c : K) :
    (s.lt v₀ (s.sub v₁ c) ↔ s.lt c (s.sub v₁ v₀)) ∧
    (s.lt (s.sub v₁ c) v₀ ↔ s.lt (s.sub v₁ v₀) c) ∧
    (s.sub v₁ c = v₀ ↔ s.sub v₁ v₀ = c) := by
  constructor
  · exact (s.lt_sub _ _ _).trans ((s.comm v₀ c) ▸ (s.lt_sub c v₁ v₀).symm)
  constructor
  · exact (s.sub_lt _ _ _).trans ((s.comm v₀ c) ▸ (s.sub_lt c v₁ v₀).symm)
  · exact (s.sub_eq _ _ _).trans ((s.comm v₀ c) ▸ (s.sub_eq c v₁ v₀).symm)
end AddScore

/-- Formal differences p−n supply an executable signed scalar example. -/
abbrev Signed := Nat × Nat
namespace Signed
def sub (x y : Signed) : Signed := (x.1 + y.2, x.2 + y.1)
def lt (x y : Signed) : Prop := x.1 + y.2 < y.1 + x.2
def same (x y : Signed) : Prop := x.1 + y.2 = y.1 + x.2

theorem reverse_three (a b c : Nat) : a + (b + c) = c + (b + a) :=
  ((Nat.add_assoc _ _ _).symm.trans (Nat.add_comm _ _)).trans (congrArg (c + ·) (Nat.add_comm _ _))

theorem swap_last (a b c : Nat) : a + b + c = a + c + b :=
  ((Nat.add_assoc _ _ _).trans (congrArg (a + ·) (Nat.add_comm _ _))).trans (Nat.add_assoc _ _ _).symm

theorem inquiry_price (x y c : Signed) :
    (lt x (sub y c) ↔ lt c (sub y x)) ∧
    (lt (sub y c) x ↔ lt (sub y x) c) ∧
    (same (sub y c) x ↔ same (sub y x) c) := by
  have left := reverse_three x.1 y.2 c.1
  have right := swap_last y.1 c.2 x.2
  unfold lt sub same
  dsimp only
  rw [left,right]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
end Signed

/-! On a permitted reference, write down actual feasibility, scored candidates
and minimizers before asking for the phase. -/
namespace Completion
inductive Phase where
  | attained | infeasible | nonfinite | unattained

def Scored {X : Type u} {L : Type v} (D : X → Prop) (cost : X → Option L) (x : X) (v : L) : Prop :=
  D x ∧ cost x = some v

def Minimum {X : Type u} {L : Type v} (le : L → L → Prop) (D : X → Prop)
    (cost : X → Option L) (x : X) (v : L) : Prop :=
  Scored D cost x v ∧ ∀ y w, Scored D cost y w → le v w

def lowerCut {X : Type u} {L : Type v} (lt : L → L → Prop) (D : X → Prop)
    (cost : X → Option L) (k : L) : Prop := ∀ x v, Scored D cost x v → lt k v

def Holds (feasible scored minimum : Prop) : Phase → Prop
  | .attained => minimum
  | .infeasible => ¬ feasible
  | .nonfinite => feasible ∧ ¬ scored
  | .unattained => scored ∧ ¬ minimum

theorem exclusive {F S M : Prop} (mf : M → S) (sf : S → F) (a b : Phase) :
    Holds F S M a → Holds F S M b → a = b := by
  cases a <;> cases b <;> intro ha hb
  · rfl
  · exact (hb (sf (mf ha))).elim
  · exact (hb.2 (mf ha)).elim
  · exact (hb.2 ha).elim
  · exact (ha (sf (mf hb))).elim
  · rfl
  · exact (ha hb.1).elim
  · exact (ha (sf hb.1)).elim
  · exact (ha.2 (mf hb)).elim
  · exact (hb ha.1).elim
  · rfl
  · exact (ha.2 hb.1).elim
  · exact (ha.2 hb).elim
  · exact (hb (sf ha.1)).elim
  · exact (hb.2 ha.1).elim
  · rfl

theorem unique_phase {F S M : Prop} (ms : M → S) (sf : S → F)
    (df : F ∨ ¬ F) (ds : F → S ∨ ¬ S) (dm : S → M ∨ ¬ M) :
    ∃ a, Holds F S M a ∧ ∀ b, Holds F S M b → b = a := by
  have one : ∃ a, Holds F S M a := by
    cases df with
    | inr nf => exact ⟨.infeasible,nf⟩
    | inl f =>
      cases ds f with
      | inr ns => exact ⟨.nonfinite,f,ns⟩
      | inl s =>
        cases dm s with
        | inl m => exact ⟨.attained,m⟩
        | inr nm => exact ⟨.unattained,s,nm⟩
  obtain ⟨a,ha⟩ := one
  exact ⟨a,ha,fun b hb => exclusive ms sf b a hb ha⟩

/-- For an actual fixed permitted reference, decide only the three
inhabitation questions reached along the feasibility chain. -/
theorem cost_unique_phase {X : Type u} {L : Type v} (le : L → L → Prop) (D : X → Prop)
    (c : X → Option L)
    (df : (∃ x, D x) ∨ ¬ ∃ x, D x)
    (ds : (∃ x, D x) → (∃ x v, Scored D c x v) ∨ ¬ ∃ x v, Scored D c x v)
    (dm : (∃ x v, Scored D c x v) →
      (∃ x v, Minimum le D c x v) ∨ ¬ ∃ x v, Minimum le D c x v) :
    ∃ a, Holds (∃ x, D x) (∃ x v, Scored D c x v) (∃ x v, Minimum le D c x v) a ∧
      ∀ b, Holds (∃ x, D x) (∃ x v, Scored D c x v) (∃ x v, Minimum le D c x v) b → b = a :=
  unique_phase (fun ⟨x,v,h⟩ => ⟨x,v,h.1⟩) (fun ⟨x,_,h⟩ => ⟨x,h.1⟩) df ds dm

/-- The pointwise content of §11.2 on a single permitted reference with a
natural score, still quantifying over every domain and every feasibility predicate. -/
def NatPhasePrinciple : Prop :=
  ∀ (X : Type) (D : X → Prop) (c : X → Option Nat),
    let F := ∃ x, D x
    let S := ∃ x v, Scored D c x v
    let M := ∃ x v, Minimum (· ≤ ·) D c x v
    ∃ a, Holds F S M a ∧ ∀ b, Holds F S M b → b = a

theorem phase_iff_excludedMiddle : NatPhasePrinciple ↔ ∀ p : Prop, p ∨ ¬ p := by
  constructor
  · intro principle p
    obtain ⟨a,ha,_⟩ := principle Unit (fun _ => p) (fun _ => some 0)
    cases a with
    | attained => obtain ⟨_,_,hm⟩ := ha; exact Or.inl hm.1.1
    | infeasible => exact Or.inr (fun hp => ha ⟨(),hp⟩)
    | nonfinite => obtain ⟨_,hp⟩ := ha.1; exact Or.inl hp
    | unattained => obtain ⟨_,_,hp,_⟩ := ha.1; exact Or.inl hp
  · intro em X D c
    exact cost_unique_phase (· ≤ ·) D c (em _) (fun _ => em _) (fun _ => em _)
end Completion

end Edition.Order

#print axioms Edition.Order.Best
#print axioms Edition.Order.weak
#print axioms Edition.Order.best_iff_no_cheaper
#print axioms Edition.Order.best_nat
#print axioms Edition.Order.GLB
#print axioms Edition.Order.all_attainments
#print axioms Edition.Order.StableEq
#print axioms Edition.Order.Score
#print axioms Edition.Order.strict_selection
#print axioms Edition.Order.naturalScore
#print axioms Edition.Order.NatSelection
#print axioms Edition.Order.selection_iff_stable_eq
#print axioms Edition.Order.codeLength
#print axioms Edition.Order.reversal_of_language
#print axioms Edition.Order.AddScore
#print axioms Edition.Order.AddScore.sub
#print axioms Edition.Order.AddScore.add_sub
#print axioms Edition.Order.AddScore.sub_add
#print axioms Edition.Order.AddScore.lt_sub
#print axioms Edition.Order.AddScore.sub_lt
#print axioms Edition.Order.AddScore.sub_eq
#print axioms Edition.Order.AddScore.inquiry_price
#print axioms Edition.Order.Signed
#print axioms Edition.Order.Signed.sub
#print axioms Edition.Order.Signed.lt
#print axioms Edition.Order.Signed.same
#print axioms Edition.Order.Signed.reverse_three
#print axioms Edition.Order.Signed.swap_last
#print axioms Edition.Order.Signed.inquiry_price
#print axioms Edition.Order.score_weak
#print axioms Edition.Order.ordered_best

#print axioms Edition.Order.Completion.Phase
#print axioms Edition.Order.Completion.Scored
#print axioms Edition.Order.Completion.Minimum
#print axioms Edition.Order.Completion.lowerCut
#print axioms Edition.Order.Completion.Holds
#print axioms Edition.Order.Completion.exclusive
#print axioms Edition.Order.Completion.unique_phase
#print axioms Edition.Order.Completion.NatPhasePrinciple
#print axioms Edition.Order.Completion.phase_iff_excludedMiddle
#print axioms Edition.Order.Completion.cost_unique_phase
