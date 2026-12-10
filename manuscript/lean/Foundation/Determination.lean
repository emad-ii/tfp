namespace LawOfPhysics.Method

def Answer {X G A : Type} (q : X → G) (f : X → A) (g : G) (a : A) : Prop :=
  ∃ x, q x = g ∧ f x = a

theorem answer_unique_at_used_ground {X G A : Type} (q : X → G) (f : X → A)
    (x : X) (invariant : ∀ y, q y = q x → f y = f x) :
    Answer q f (q x) (f x) ∧ ∀ a, Answer q f (q x) a → a = f x := by
  refine ⟨⟨x, rfl, rfl⟩, ?_⟩
  rintro a ⟨y, hq, hf⟩
  exact hf.symm.trans (invariant y hq)

theorem no_single_answer_of_fork {X G A : Type} {q : X → G} {f : X → A}
    {x y : X} (same : q x = q y) (different : f x ≠ f y) :
    ¬ ∃ h : G → A, ∀ z, h (q z) = f z := by
  rintro ⟨h, hh⟩
  exact different ((hh x).symm.trans ((congrArg h same).trans (hh y)))

theorem answer_comp {X G A B : Type} (q : X → G) (f : X → A) (h : A → B)
    (g : G) (b : B) :
    Answer q (h ∘ f) g b ↔ ∃ a, Answer q f g a ∧ h a = b := by
  constructor
  · rintro ⟨x, hq, hb⟩
    exact ⟨f x, ⟨x, hq, rfl⟩, hb⟩
  · rintro ⟨a, ⟨x, hq, rfl⟩, hb⟩
    exact ⟨x, hq, hb⟩

theorem downstream_unique_at_used_ground {X G A B : Type} (q : X → G) (f : X → A)
    (h : A → B) (x : X)
    (constantOnAnswers : ∀ a, Answer q f (q x) a → h a = h (f x)) :
    Answer q (h ∘ f) (q x) (h (f x)) ∧
      ∀ b, Answer q (h ∘ f) (q x) b → b = h (f x) := by
  apply answer_unique_at_used_ground
  intro y hq
  exact constantOnAnswers (f y) ⟨y, hq, rfl⟩

/-- The answer rule factors uniquely through the quotient by its stated grounds. -/
theorem invariant_iff_unique_factor {X G A : Type} (q : X → G) (f : X → A) :
    (∀ x y, q x = q y → f x = f y) ↔
      ∃ h : Quot (fun x y => q x = q y) → A,
        (∀ x, h (Quot.mk _ x) = f x) ∧
        ∀ k : Quot (fun x y => q x = q y) → A,
          (∀ x, k (Quot.mk _ x) = f x) → k = h := by
  constructor
  · intro invariant
    refine ⟨Quot.lift f invariant, fun _ => rfl, ?_⟩
    intro k agrees
    funext z
    induction z using Quot.ind with
    | mk x => exact agrees x
  · rintro ⟨h, agrees, _⟩ x y eq
    exact (agrees x).symm.trans
      ((congrArg h (Quot.sound eq)).trans (agrees y))

#print axioms invariant_iff_unique_factor
#print axioms answer_unique_at_used_ground
#print axioms no_single_answer_of_fork
#print axioms answer_comp
#print axioms downstream_unique_at_used_ground

end LawOfPhysics.Method

/-- Descending through a presentation map does not force equivariance under
a separately supplied redescription of the problems. -/
theorem factorization_not_transport :
    (∀ x y : Bool, id x = id y → id x = id y) ∧
    ¬ (∀ x : Bool, id (!x) = id x) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro h
  have h' := h false
  simp at h'

#print axioms factorization_not_transport
