set_option genInjectivity false
namespace Edition.UniqueMinimumReport
universe u v
variable {A : Type u} {S : Type v}

def best (allow : A → Prop) (score : A → S) (le : S → S → Prop) (a : A) : Prop :=
  allow a ∧ ∀ x, allow x → le (score a) (score x)

def singleton (R : A → Prop) (h : A) : Prop :=
  ∀ a, R a ↔ a = h

/-- The complete report is a point exactly when an attained optimum has
no other allowed action of equivalent optimal score. This uses no
conversion from negative inequality to strict numerical separation. -/
theorem singletonIffAttainedAndUnique
    (allow : A → Prop) (score : A → S) (le : S → S → Prop)
    (trans : ∀ {a b c}, le a b → le b c → le a c) (h : A) :
    singleton (best allow score le) h ↔
      best allow score le h ∧
        ∀ a, allow a → le (score a) (score h) → a = h := by
  constructor
  · intro one
    have hbest := (one h).mpr rfl
    exact ⟨hbest,fun a ok smaller => (one a).mp
      ⟨ok,fun b ob => trans smaller (hbest.2 b ob)⟩⟩
  · intro data a
    exact ⟨fun b => data.2 a b.1 (b.2 h data.1.1),
      fun eq => eq.symm ▸ data.1⟩

theorem twoBestRemain (allow : A → Prop) (score : A → S) (le : S → S → Prop)
    {a b : A} (aa : best allow score le a) (bb : best allow score le b) (ab : a ≠ b) :
    ¬ ∃ h, singleton (best allow score le) h :=
  fun ⟨_h,certificate⟩ => ab (((certificate _).mp aa).trans ((certificate _).mp bb).symm)

end Edition.UniqueMinimumReport
#print axioms Edition.UniqueMinimumReport.singletonIffAttainedAndUnique
#print axioms Edition.UniqueMinimumReport.twoBestRemain
