set_option genInjectivity false

namespace Edition.DomainClosureBoundary

universe u v
variable {X : Type u} {Y : Type v}

def Guard (T : X → Prop) (e : X) (P : Prop) (x : X) : Prop :=
  T x ∧ (x = e → P)

def Adherent (box : X → (X → Prop) → Prop) (D : X → Prop) (x : X) : Prop :=
  ∀ U, box x U → ∃ y, U y ∧ D y

def OpenComplement (box : X → (X → Prop) → Prop) (D : X → Prop) : Prop :=
  ∀ x, ¬ D x → ∃ U, box x U ∧ ∀ y, U y → ¬ D y

def AdherenceClosed (box : X → (X → Prop) → Prop) (D : X → Prop) : Prop :=
  ∀ x, Adherent box D x → D x

def ContinuousOn (b : X → (X → Prop) → Prop) (w : Y → (Y → Prop) → Prop)
    (f : X → Y) (D : X → Prop) : Prop :=
  ∀ x, D x → ∀ V, w (f x) V →
    ∃ U, b x U ∧ ∀ y, U y → D y → V (f y)

theorem negative_membership {T : X → Prop} {e x : X} {P : Prop} (h : ¬¬P) :
    (¬ Guard T e P x) ↔ ¬ T x :=
  ⟨fun ng tx => h (fun p => ng ⟨tx, fun _ => p⟩), fun nt g => nt g.1⟩

theorem at_mark {T : X → Prop} {e : X} {P : Prop} (he : T e) :
    Guard T e P e ↔ P :=
  ⟨fun g => g.2 rfl, fun p => ⟨he, fun _ => p⟩⟩

theorem other_point {T : X → Prop} {e x : X} {P : Prop} (h : x ≠ e) :
    Guard T e P x ↔ T x :=
  ⟨fun g => g.1, fun ht => ⟨ht, fun eq => (h eq).elim⟩⟩

theorem same_marked_graph {M : Type v} {T : X → Prop} {e : X} {P : Prop}
    (marks : M → X) (apart : ∀ m, marks m ≠ e) (f : X → Y) (m : M) (z : Y) :
    (Guard T e P (marks m) ∧ f (marks m) = z) ↔ (T (marks m) ∧ f (marks m) = z) :=
  ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨(other_point (apart m)).mpr h.1,h.2⟩⟩

theorem guarded_down {T : X → Prop} {e : X} {P : Prop} (le : X → X → Prop)
    (down : ∀ x y, T y → le x y → T x)
    (maximal : ∀ y, T y → le e y → y = e) :
    ∀ x y, Guard T e P y → le x y → Guard T e P x := by
  intro x y h lo
  refine ⟨down x y h.1 lo, ?_⟩
  intro xe
  cases xe
  exact h.2 (maximal y h.1 lo)

theorem guarded_open_complement {b : X → (X → Prop) → Prop} {T : X → Prop}
    {e : X} {P : Prop} (h : ¬¬P) (hc : OpenComplement b T) :
    OpenComplement b (Guard T e P) := by
  intro x ng
  obtain ⟨U,hU,out⟩ := hc x ((negative_membership h).mp ng)
  exact ⟨U,hU,fun y uy gy => out y uy gy.1⟩

theorem guarded_continuous {b : X → (X → Prop) → Prop} {w : Y → (Y → Prop) → Prop}
    {f : X → Y} {T : X → Prop} {e : X} {P : Prop} (hc : ContinuousOn b w f T) :
    ContinuousOn b w f (Guard T e P) := by
  intro x hx V hv
  obtain ⟨U,hU,inside⟩ := hc x hx.1 V hv
  exact ⟨U,hU,fun y uy gy => inside y uy gy.1⟩

theorem adherence_double_negation {b : X → (X → Prop) → Prop} {D : X → Prop}
    (c : OpenComplement b D) {x} (hits : Adherent b D x) : ¬¬D x := by
  intro nx
  obtain ⟨U,u,out⟩ := c x nx
  obtain ⟨y,hy,d⟩ := hits U u
  exact out y hy d

theorem closed_of_stable {b : X → (X → Prop) → Prop} {D : X → Prop}
    (c : OpenComplement b D) (stable : ∀ x, (¬¬D x) → D x) : AdherenceClosed b D :=
  fun x hits => stable x (adherence_double_negation c hits)

theorem punctured_adherent {b : X → (X → Prop) → Prop} {T : X → Prop}
    {e : X} {P : Prop} (hits : Adherent b (fun x => T x ∧ x ≠ e) e) :
    Adherent b (Guard T e P) e := by
  intro U u
  obtain ⟨x,hx,t,apart⟩ := hits U u
  exact ⟨x,hx,(other_point apart).mpr t⟩

theorem guarded_closed_iff {b : X → (X → Prop) → Prop} {T : X → Prop}
    {e : X} {P : Prop} (closedT : AdherenceClosed b T)
    (hits : Adherent b (fun x => T x ∧ x ≠ e) e) :
    AdherenceClosed b (Guard T e P) ↔ P := by
  constructor
  · intro closedD
    exact (closedD e (punctured_adherent hits)).2 rfl
  · intro p x approach
    refine ⟨closedT x ?_, fun _ => p⟩
    intro U u
    obtain ⟨y,hy,g⟩ := approach U u
    exact ⟨y,hy,g.1⟩

/-- If actual readouts attain a cofinal domain cover, that cover suffices without closure. -/
theorem domain_of_attained_cover {T D : X → Prop} (le : X → X → Prop)
    (down : ∀ x y, D y → le x y → D x)
    (sound : ∀ x, D x → T x)
    (cover : ∀ x, T x → ∃ y, D y ∧ le x y) :
    ∀ x, D x ↔ T x := by
  intro x
  refine ⟨sound x, fun tx => ?_⟩
  obtain ⟨y,dy,lo⟩ := cover x tx
  exact down x y dy lo

/-- The usual convergent sequence with a point at infinity. Every finite point is isolated. -/
def SeqBox : Option Nat → (Option Nat → Prop) → Prop
  | some n, U => U (some n)
  | none, U => U none ∧ ∃ k, ∀ n, k ≤ n → U (some n)

def SeqGuard (P : Prop) := Guard (fun _ : Option Nat => True) none P

theorem sequence_approaches :
    Adherent SeqBox (fun x : Option Nat => True ∧ x ≠ none) none := by
  intro U h
  obtain ⟨_,k,tail⟩ := h
  exact ⟨some k,tail k (Nat.le_refl k),True.intro,fun h => nomatch h⟩

theorem sequence_open_iff (P : Prop) : OpenComplement SeqBox (SeqGuard P) ↔ ¬¬P := by
  constructor
  · intro c np
    obtain ⟨U,h,absent⟩ := c none (fun g => np (g.2 rfl))
    obtain ⟨n,un,g⟩ := punctured_adherent (P := P) sequence_approaches U h
    exact absent n un g
  · intro nn
    apply guarded_open_complement nn
    intro x nt
    exact (nt True.intro).elim

theorem sequence_closed_iff (P : Prop) : AdherenceClosed SeqBox (SeqGuard P) ↔ P :=
  guarded_closed_iff (fun _ _ => True.intro) sequence_approaches

theorem all_sequence_upgrades_iff :
    (∀ P, OpenComplement SeqBox (SeqGuard P) → AdherenceClosed SeqBox (SeqGuard P)) ↔
      ∀ P : Prop, (¬¬P) → P :=
  ⟨fun upgrade P nn => (sequence_closed_iff P).mp (upgrade P ((sequence_open_iff P).mpr nn)),
   fun eliminate P openD => (sequence_closed_iff P).mpr (eliminate P ((sequence_open_iff P).mp openD))⟩

end Edition.DomainClosureBoundary

#print axioms Edition.DomainClosureBoundary.negative_membership
#print axioms Edition.DomainClosureBoundary.at_mark
#print axioms Edition.DomainClosureBoundary.other_point
#print axioms Edition.DomainClosureBoundary.same_marked_graph
#print axioms Edition.DomainClosureBoundary.guarded_down
#print axioms Edition.DomainClosureBoundary.guarded_open_complement
#print axioms Edition.DomainClosureBoundary.guarded_continuous
#print axioms Edition.DomainClosureBoundary.adherence_double_negation
#print axioms Edition.DomainClosureBoundary.closed_of_stable
#print axioms Edition.DomainClosureBoundary.punctured_adherent
#print axioms Edition.DomainClosureBoundary.guarded_closed_iff
#print axioms Edition.DomainClosureBoundary.domain_of_attained_cover
#print axioms Edition.DomainClosureBoundary.sequence_approaches
#print axioms Edition.DomainClosureBoundary.sequence_open_iff
#print axioms Edition.DomainClosureBoundary.sequence_closed_iff
#print axioms Edition.DomainClosureBoundary.all_sequence_upgrades_iff
