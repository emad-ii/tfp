import Edition.Reports
namespace Edition.ReportControls
universe u v

theorem selected_report {A : Type u} (K : A → Prop) (s : {a // K a}) (x : A) :
    (K x ∧ x = s.val) ↔ x = s.val :=
  ⟨And.right,fun h => ⟨h.symm ▸ s.property,h⟩⟩

/-- A singleton at the outer reporting level means one equivalence class.
Keep both inner descriptions and their distinct, supported tagged outcomes. -/
theorem higher_answer_not_singleton {D : Type u} {O : D → Type v}
    (answer : (d : D) → O d → Prop) (s : Setoid (Sigma O))
    {a b : Sigma O} (ha : answer a.1 a.2) (hb : answer b.1 b.2) (distinct : ¬ s.r a b) :
    ¬ ∃ z : Sigma O, ∀ x : Sigma O, (∃ y : Sigma O, answer y.1 y.2 ∧ s.r y x) ↔ s.r x z :=
  fun ⟨_,hz⟩ => distinct (s.trans ((hz a).mp ⟨a,ha,s.refl _⟩)
    (s.symm ((hz b).mp ⟨b,hb,s.refl _⟩)))

/-- Identical signal under both truth labels, opposite accuracies. -/
theorem no_calibration_from_constant_signal :
    ¬ ∃ f : Unit → Bool, ∀ b : Bool, f () = b :=
  fun ⟨_,h⟩ => Bool.noConfusion ((h false).symm.trans (h true))

end Edition.ReportControls
#print axioms Edition.ReportControls.selected_report
#print axioms Edition.ReportControls.higher_answer_not_singleton
#print axioms Edition.ReportControls.no_calibration_from_constant_signal
