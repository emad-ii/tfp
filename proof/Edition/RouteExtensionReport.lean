set_option genInjectivity false
namespace Edition.RouteExtensionReport
universe u
variable {W : Type u}

def validates (scope accept Q : W → Prop) : Prop :=
  ∀ w, scope w → accept w → Q w

/-- Re-expanding the positive union is exact in both directions. Overlap
with the old scope is already covered, so its membership is never decided. -/
theorem originalAndExtension (P Q accept old new : W → Prop)
    (entails : ∀ w, P w → Q w) (oldSound : validates old accept P) :
    validates old accept Q ∧
      (validates (fun w => old w ∨ new w) accept Q ↔ validates new accept Q) := by
  have prior : validates old accept Q := fun w scope test => entails w (oldSound w scope test)
  exact ⟨prior,
    fun enlarged w hw ha => enlarged w (Or.inr hw) ha,
    fun extension w cover ha => cover.elim
      (fun oldMem => prior w oldMem ha)
      (fun newMem => extension w newMem ha)⟩

theorem counterexampleInherited (P Q : W → Prop)
    (entails : ∀ w, P w → Q w) :
    ∀ w, ¬ Q w → ¬ P w :=
  fun w notQ affirmative => notQ (entails w affirmative)

/-- The enlarged route's complete observed answer is pointwise. Neither a
Boolean decision for a test nor extensional identity of its predicate is used. -/
theorem acceptedScopeReport (old new accept Q : W → Prop) :
    (∀ w, (old w ∨ new w) ∧ accept w → Q w) ↔
      validates old accept Q ∧ validates new accept Q := by
  constructor
  · intro h
    exact ⟨fun w o a => h w ⟨Or.inl o,a⟩, fun w n a => h w ⟨Or.inr n,a⟩⟩
  · intro h w evidence
    rcases evidence with ⟨cover,permit⟩
    exact cover.elim (fun o => h.1 w o permit) (fun n => h.2 w n permit)

end Edition.RouteExtensionReport
#print axioms Edition.RouteExtensionReport.originalAndExtension
#print axioms Edition.RouteExtensionReport.counterexampleInherited
#print axioms Edition.RouteExtensionReport.acceptedScopeReport
