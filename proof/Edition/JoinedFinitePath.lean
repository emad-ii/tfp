import Edition.Cascade
set_option genInjectivity false

namespace Edition.FinitePathIntegration
open Edition.Optimization Edition.Cascade
universe u v

/-- A report of the final law ranges over *all* first-stage readouts and
all surviving revisions. The same readout supplies the first-stage law and
the second-stage KL reference. There is no selected midpoint. -/
theorem completeFinalReport {X : Type u} {O : Type v} (xs : List X)
    (initial retained fresh : (X → Nat) → Prop)
    (valid : ∀ x, initial x → 0 < sumMass xs x) (atoms : 0 < xs.length)
    (out : (X → Nat) → O) (eqOut : Setoid O) (o : O) :
    Foundation.RelationalMethod.answer
      (fun h : EventReadout X × (X → Nat) =>
        NormalizedPath xs (cost xs) (fun _ : Unit => True) (fun _ _ => 1)
          initial retained fresh () h.1.atom h.2)
      (fun h => out h.2) eqOut o ↔
    ∃ b : EventReadout X, ∃ q,
      NormalizedMax xs initial b.atom ∧
      NormalizedOpt xs b.atom (fun x => retained x ∧ fresh x) q ∧
      eqOut.r (out q) o := by
  constructor
  · intro h
    obtain ⟨⟨b,q⟩, hp, ho⟩ := h
    have hc := (counting_then_revision b xs initial retained fresh q valid atoms).mp hp
    exact ⟨b,q,hc.1,hc.2,ho⟩
  · intro h
    obtain ⟨b,q,hm,hk,ho⟩ := h
    have hc := (counting_then_revision b xs initial retained fresh q valid atoms).mpr ⟨hm,hk⟩
    exact ⟨⟨b,q⟩,hc,ho⟩

/-- Any realized positive coordinate has an additive reading. This guards the
existential over readouts against silently dropping normalized histograms. -/
def ofAtoms {X : Type u} (q : X → Nat) : EventReadout X :=
  ⟨fun xs => match xs with
    | [] => 0
    | [i] => q i
    | i :: j :: rest => sumMass (i :: j :: rest) q,
   rfl, by
    intro i rest hi hd
    cases rest with
    | nil => exact (Nat.add_zero _).symm
    | cons j rest =>
      cases rest with
      | nil => exact congrArg (q i + ·) (Nat.add_zero _)
      | cons k rest => rfl⟩

theorem ofAtoms_atom {X : Type u} (q : X → Nat) (i : X) :
    (ofAtoms q).atom i = q i := rfl

/-- With a pure finite histogram as the observed carrier, a normal form of
the report is the relational composition of all first-stage and second-stage
answers. This reindexing preserves weak existence as well as every tie. -/
theorem completeFinalReport_atoms {X : Type u} {O : Type v} (xs : List X)
    (initial retained fresh : (X → Nat) → Prop)
    (valid : ∀ x, initial x → 0 < sumMass xs x) (atoms : 0 < xs.length)
    (out : (X → Nat) → O) (eqOut : Setoid O) (o : O) :
    Foundation.RelationalMethod.answer
      (fun h : EventReadout X × (X → Nat) =>
        NormalizedPath xs (cost xs) (fun _ : Unit => True) (fun _ _ => 1)
          initial retained fresh () h.1.atom h.2)
      (fun h => out h.2) eqOut o ↔
    ∃ mid q : X → Nat,
      NormalizedMax xs initial mid ∧
      NormalizedOpt xs mid (fun x => retained x ∧ fresh x) q ∧
      eqOut.r (out q) o := by
  refine (completeFinalReport xs initial retained fresh valid atoms out eqOut o).trans ?_
  constructor
  · intro h
    obtain ⟨b,q,hm,hq,ho⟩ := h
    exact ⟨b.atom,q,hm,hq,ho⟩
  · intro h
    obtain ⟨mid,q,hm,hq,ho⟩ := h
    exact ⟨ofAtoms mid,q,hm,hq,ho⟩

end Edition.FinitePathIntegration

#print axioms Edition.FinitePathIntegration.completeFinalReport
#print axioms Edition.FinitePathIntegration.ofAtoms_atom

#print axioms Edition.FinitePathIntegration.completeFinalReport_atoms
