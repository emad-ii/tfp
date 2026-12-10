set_option genInjectivity false
namespace Edition.ContinuationReport
universe u v
variable {X : Type u} {Y : Type v}

def revised (f : X → Y) (mark : X) (alternative : Y) (x : X) (y : Y) : Prop :=
  (x = mark ∧ y = alternative) ∨ (x ≠ mark ∧ y = f x)

theorem atMark (f : X → Y) (x : X) (a y : Y) :
    revised f x a x y ↔ y = a :=
  ⟨fun h => h.elim And.right (fun extra => False.elim (extra.1 rfl)),
    fun e => Or.inl ⟨rfl,e⟩⟩

theorem atOther (f : X → Y) (mark x : X) (a y : Y) (neq : x ≠ mark) :
    revised f mark a x y ↔ y = f x :=
  ⟨fun h => h.elim (fun eq => False.elim (neq eq.1)) And.right,
    fun e => Or.inr ⟨neq,e⟩⟩

theorem singleValued (f : X → Y) (mark : X) (a : Y) :
    ∀ x v w, revised f mark a x v → revised f mark a x w → v = w := by
  intro x v w one two
  rcases one with ⟨same,ve⟩ | ⟨apart,ve⟩
  · subst x
    exact ve.trans ((atMark f mark a w).mp two).symm
  · exact ve.trans ((atOther f mark x a w apart).mp two).symm

/-- Exact strength of selecting a value of this one-label replacement at
every input. The relation itself takes no equality decision. -/
theorem totalIffSeparation (f : X → Y) (mark : X) (a : Y) :
    (∀ x, ∃ y, revised f mark a x y) ↔ ∀ x, x = mark ∨ x ≠ mark := by
  constructor
  · intro total x
    obtain ⟨_,r⟩ := total x
    exact r.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  · intro decide x
    exact (decide x).elim (fun same => ⟨a,Or.inl ⟨same,rfl⟩⟩)
      (fun apart => ⟨f x,Or.inr ⟨apart,rfl⟩⟩)

theorem pointwiseNoAbsentValue (f : X → Y) (mark : X) (a : Y) :
    ∀ x, ¬ ¬ ∃ y, revised f mark a x y := by
  intro x no
  have apart : x ≠ mark := fun e => no ⟨a,Or.inl ⟨e,rfl⟩⟩
  exact no ⟨f x,Or.inr ⟨apart,rfl⟩⟩

def replaceAt (f : X → Y) (mark : X) (a : Y)
    (separate : (x : X) → Decidable (x = mark)) (x : X) : Y :=
  match separate x with
  | .isTrue _ => a
  | .isFalse _ => f x

theorem validatedReplacement (f : X → Y) (mark : X) (a : Y)
    (separate : (x : X) → Decidable (x = mark)) :
    ∀ x, revised f mark a x (replaceAt f mark a separate x) := by
  intro x
  unfold replaceAt
  cases separate x with
  | isTrue eq => exact Or.inl ⟨eq,rfl⟩
  | isFalse neq => exact Or.inr ⟨neq,rfl⟩

/-- All observed graph pairs away from the mark are preserved. -/
theorem preservesData (D : X → Y → Prop) (f : X → Y) (mark : X) (a : Y)
    (covers : ∀ x y, D x y → y = f x)
    (outside : ∀ y, ¬ D mark y) :
    ∀ x y, D x y → revised f mark a x y := by
  intro x y row
  have neq : x ≠ mark := fun eq => outside y (eq ▸ row)
  exact (atOther f mark x a y neq).mpr (covers x y row)

end Edition.ContinuationReport
#print axioms Edition.ContinuationReport.singleValued
#print axioms Edition.ContinuationReport.totalIffSeparation
#print axioms Edition.ContinuationReport.pointwiseNoAbsentValue
#print axioms Edition.ContinuationReport.validatedReplacement
#print axioms Edition.ContinuationReport.preservesData
