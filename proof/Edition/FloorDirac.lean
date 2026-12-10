import Edition.FiniteHiddenFloor
set_option genInjectivity false

namespace Edition.FiniteHiddenFloor.Dirac
universe u v
variable {V : Type u} [Cone V] {A : Type v}

/-- On a binary signal with unit mass on false, an event is any Boolean
indicator. All functions on the discrete domain are measurable. -/
def signal (V : Type u) [Cone V] : Signal Bool (Bool → Bool) V where
  whole := fun _ => true
  volume e := if e false then 1 else 0
  measurable _ := True
  conull f := f false
  integral e f := if e false then f false else 0
  all _ h := h false
  weaken h imp := imp false h
  and hf hg := ⟨hf,hg⟩
  measConst _ := trivial
  measAdd _ _ := trivial
  measMul _ _ := trivial
  measCap _ := trivial
  measGapOne _ := trivial
  integralOne _ := rfl
  integralZero e := by cases e false <;> rfl
  integralAdd e {f g} _ _ := by
    cases e false with
    | false => exact (Cone.zeroAdd (0:V)).symm
    | true => rfl
  integralCongr e {_f _g} _ _ h := by cases e false with
                              | false => rfl
                              | true => exact h
  densityUnique _ _ same := same (fun _ => true)

def joint (p : A → V) (a : A) (e : Bool → Bool) : V :=
  if e false then p a else 0

/-- Rectangle equality in the actual two-point test fixes precisely the observed row. -/
theorem fixed_observed (xs : List A) (p : A → V) (q : A → Bool → V)
    (norm : ∀ s, total xs (fun i => q i s) = 1) :
    (signal V).Conditional xs (joint p) q ↔ ∀ i, q i false = p i := by
  constructor
  · intro h i
    exact h.2.2 i (fun _ => true)
  · intro h
    refine ⟨fun _ => trivial,norm,?_⟩
    intro i e
    change (if e false then q i false else 0) = (if e false then p i else 0)
    cases e false with
    | false => rfl
    | true => exact h i

private theorem totalZero (xs : List A) : total xs (fun _ => (0:V))=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (Cone.zeroAdd _).trans ih

theorem repairZero (xs : List A) (p : A → V) (a : A) :
    repair xs p (fun _ => 0) a = p a := by
  change (0:V)*cap (total xs (fun _ => 0)) + p a*Cone.gap 1 (total xs (fun _ => 0)*cap (total xs (fun _ => 0))) = p a
  rw [totalZero,Cone.zeroMul,Cone.zeroAdd]
  have g : Cone.gap (1:V) 0 = 1 :=
    (Cone.zeroAdd _).symm.trans (Cone.gapAdd (Cone.zeroBelow 1))
  rw [g,Cone.mulComm,Cone.oneMul]

/-- A density with zero entries at the null outcome is repaired to the
original prior there and still realizes every retained rectangle. -/
theorem zero_null_test (xs : List A) (p : A → V) (hp : total xs p = 1) :
    let d := fun (i : A) (s : Bool) => if s then (0:V) else p i
    let q := fun i s => repair xs p (fun j => d j s) i
    (signal V).Conditional xs (joint p) q ∧ ∀ i, q i true = p i := by
  dsimp only
  exact ⟨(fixed_observed xs p _ (fun _ => repairNormalized xs p _ hp)).mpr
            (fun i => repairFixes xs p p hp i),
         fun i => repairZero xs p i⟩

end Edition.FiniteHiddenFloor.Dirac
#print axioms Edition.FiniteHiddenFloor.Dirac.fixed_observed
#print axioms Edition.FiniteHiddenFloor.Dirac.repairZero
#print axioms Edition.FiniteHiddenFloor.Dirac.zero_null_test
