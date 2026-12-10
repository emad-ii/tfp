import Foundation.MUOperations

/-! An axiom-free interface for the two headline report results in §3.
Answer data are related, not chosen from propositional existence. -/
namespace Foundation.RelationalMethod

universe u v w

section DependentDescent

variable {X : Type u} {G : Type v} {A : G → Type w}
variable (q : X → G) (f : (x : X) → A (q x))

def graph (g : G) (a : A g) : Prop :=
  ∃ x, ∃ e : q x = g, (e ▸ f x) = a

def invariant : Prop := ∀ x y, q x = q y → HEq (f x) (f y)

theorem transport_heq {g k : G} (e : g = k) (a : A g) : HEq (e ▸ a) a := by
  cases e
  rfl

theorem graph_at (h : invariant q f) (x : X) (a : A (q x)) :
    graph q f (q x) a ↔ f x = a := by
  constructor
  · intro ha
    obtain ⟨y, e, he⟩ := ha
    have hr : HEq (e ▸ f y) (f y) := transport_heq e (f y)
    exact (eq_of_heq (hr.trans (h y x e))).symm.trans he
  · intro ha
    exact ⟨x, rfl, ha⟩

theorem invariant_iff_graph_single_valued :
    invariant q f ↔
      ∀ g (a b : A g), graph q f g a → graph q f g b → a = b := by
  constructor
  · intro h g a b ha hb
    obtain ⟨x, e, ha⟩ := ha
    cases e
    exact ((graph_at q f h x a).mp ⟨x, rfl, ha⟩).symm.trans
      ((graph_at q f h x b).mp hb)
  · intro h x y e
    have hy := h (q y) (e ▸ f x) (f y) ⟨x, e, rfl⟩ ⟨y, rfl, rfl⟩
    have hr : HEq (f x) (e ▸ f x) := (transport_heq e (f x)).symm
    exact hr.trans (heq_of_eq hy)

theorem attained_iff_graph_nonempty (g : G) :
    (∃ x, q x = g) ↔ ∃ a : A g, graph q f g a := by
  constructor
  · intro h
    obtain ⟨x, e⟩ := h
    exact ⟨e ▸ f x, x, e, rfl⟩
  · intro h
    obtain ⟨_, x, e, _⟩ := h
    exact ⟨x, e⟩

theorem graph_unique_everywhere (onto : ∀ g, ∃ x, q x = g) (h : invariant q f) :
    ∀ g, ∃ a : A g, graph q f g a ∧ ∀ b, graph q f g b → b = a := by
  intro g
  obtain ⟨a, ha⟩ := (attained_iff_graph_nonempty q f g).mp (onto g)
  exact ⟨a, ha, fun b hb => (invariant_iff_graph_single_valued q f).mp h g b a hb ha⟩

end DependentDescent

section FullReport

variable {H : Type u} {O : Type v}
variable (ok : H → Prop) (out : H → O) (s : Setoid O)

def answer (o : O) : Prop := ∃ h, ok h ∧ s.r (out h) o

theorem answer_invariant {o p : O} (e : s.r o p) :
    answer ok out s o ↔ answer ok out s p :=
  ⟨fun ⟨h, hh, he⟩ => ⟨h, hh, s.trans he e⟩,
   fun ⟨h, hh, he⟩ => ⟨h, hh, s.trans he (s.symm e)⟩⟩

theorem full_report_unique_pointwise :
    ∃ R : O → Prop, (∀ o, R o ↔ answer ok out s o) ∧
      ∀ S : O → Prop, (∀ o, S o ↔ answer ok out s o) → ∀ o, S o ↔ R o :=
  ⟨answer ok out s, fun _ => Iff.rfl, fun _ hs o => hs o⟩

theorem one_answer_class_iff :
    (∃ o, answer ok out s o ∧ ∀ p, answer ok out s p → s.r p o) ↔
      (∃ h, ok h) ∧ ∀ h k, ok h → ok k → s.r (out h) (out k) := by
  constructor
  · intro h
    obtain ⟨o, ha, hu⟩ := h
    obtain ⟨x, hx, _⟩ := ha
    exact ⟨⟨x, hx⟩, fun a b ha hb =>
      s.trans (hu (out a) ⟨a, ha, s.refl _⟩) (s.symm (hu (out b) ⟨b, hb, s.refl _⟩))⟩
  · intro h
    obtain ⟨⟨x, hx⟩, hs⟩ := h
    refine ⟨out x, ⟨x, hx, s.refl _⟩, ?_⟩
    intro p hp
    obtain ⟨y, hy, he⟩ := hp
    exact s.trans (s.symm he) (hs y x hy hx)

end FullReport

#print axioms graph
#print axioms transport_heq
#print axioms graph_at
#print axioms invariant_iff_graph_single_valued
#print axioms attained_iff_graph_nonempty
#print axioms graph_unique_everywhere
#print axioms answer
#print axioms answer_invariant
#print axioms full_report_unique_pointwise
#print axioms one_answer_class_iff
end Foundation.RelationalMethod
