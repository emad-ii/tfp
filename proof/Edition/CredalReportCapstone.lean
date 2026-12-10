import Edition.CredalDetermination
set_option genInjectivity false

namespace Edition.CredalReportCapstone
open Edition.CredalDetermination (DN dominates report)
universe u v w

/-- The expected-payoff comparison table is the retained input. Its order
laws come from the ordinary score order, not from a dominance decision. -/
theorem exactReport {A : Type u} {P : Type v} {V : Type w}
    (allow : P → Prop) (value : A → P → V) (le lt : V → V → Prop)
    (strictIrrefl : ∀ x, ¬ lt x x)
    (weakTrans : ∀ {x y z}, le x y → le y z → le x z)
    (strictWeak : ∀ {x y z}, lt x y → le y z → lt x z)
    (head : A) (tail : List A) :
    let menu := head :: tail
    let d := dominates allow value le lt
    let R := report d menu
    (∀ a, R a ↔ a ∈ menu ∧ ∀ b, b ∈ menu → ¬ d b a) ∧
    (∀ a b, b ∈ menu → d b a → ¬ R a) ∧
    (∀ a, a ∈ menu → ¬ R a → DN (∃ b, b ∈ menu ∧ d b a)) ∧
    DN (∃ a, R a) ∧
    (∀ a, (R a ∧ ∀ b, R b → b = a) ↔ ∀ b, R b ↔ b = a) ∧
    (∀ a b, R a → R b → a ≠ b → ¬ ∃ h, ∀ k, R k ↔ k = h) := by
  dsimp only
  have laws := Edition.CredalDetermination.dominanceStrict
    allow value le lt strictIrrefl weakTrans strictWeak
  refine ⟨fun _ => Iff.rfl,
    fun _ _ mem hd => Edition.CredalDetermination.exhibitedDominatesExcludes _ _ mem hd,
    fun _ mem out => Edition.CredalDetermination.outsideDoubleNegated _ _ mem out,
    Edition.CredalDetermination.finiteReportDoubleNegated _ laws.1 laws.2 head tail,
    ?_, ?_⟩
  · intro a
    exact ⟨fun ⟨ae,only⟩ b => ⟨only b,fun e => e.symm ▸ ae⟩,
      fun h => ⟨(h a).mpr rfl,fun b yes => (h b).mp yes⟩⟩
  · intro a b ha hb ne single
    obtain ⟨_h,s⟩ := single
    exact ne (((s a).mp ha).trans ((s b).mp hb).symm)

end Edition.CredalReportCapstone
#print axioms Edition.CredalReportCapstone.exactReport
