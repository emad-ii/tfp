import Edition.MarkedRationalEnvelope

set_option genInjectivity false
namespace Edition.MarkedHistoryEnvelope
open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Mark Partition)
open Optimization RealKLExtension SourceApproximation OperationalInteriorKL
open InteriorKL BoundaryEnvelope SmoothingLimit MarkedHardRows
universe u v w
variable {S : Type u} {G : Grid S} {X : Type}
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))

private theorem center {x U} (b : OperationalJoin.Box C x U) : U x := by
  induction b with
  | whole => exact True.intro
  | low _ h => exact h
  | high _ h => exact h
  | meet _ _ h k => exact ⟨h,k⟩

private def constantTrace (L : List X) (target : X→S) (q : X→Nat) (h : ExactRow (G:=G) L target q) :
    Trace C L target where
  counts _ := q
  total _ := h.1
  reads i hi _U b := ⟨0, fun _ _ => h.2 i hi ▸ center C b⟩

/-- The open lower envelope tests every pair of original observable histories;
each path may change support, and a failed absolute-continuity test counts as infinity. -/
def HistoryEnvelope (cell : X→E) (L : List X) {c d : K}
    (initial : ∀ i, History R c (cell i)) (reached : ∀ i, History R d (cell i)) (m n : Nat) : Prop :=
  ∃ a b : Nat, 0<b ∧ m*b<a*n ∧
   ∀ (r : HistoryTrace C R L cell reached) (s : HistoryTrace C R L cell initial),
    ∃ T, ∀ k, T≤k → Clears L (r.counts k) (s.counts k) (r.total k) (s.total k) a b

include O P F D

/-- Exact observed rows suffice, with arbitrary zeros and independent totals.
The reverse implication uses the constant histories of the very same observations. -/
theorem exact_rows [DecidableEq X] (cell : X→E) (L : List X) (nd : L.Nodup) {c d : K}
    (initial : ∀ i, History R c (cell i)) (reached : ∀ i, History R d (cell i))
    (p q : X→Nat) (before : ExactRow (G:=G) L (fun i=>R.read c (cell i)) p)
    (after : ExactRow (G:=G) L (fun i=>R.read d (cell i)) q) (supp : Supported L q p) :
    let raw := RationalKL.finiteValue L q p after.1 before.1 ((cost_finite_iff L q p after.1).mpr supp)
    ∃ v : RealName, (∀ k, v.num k=upperNum raw k ∧ v.den k=upperDen raw k) ∧
      ∀ m n, Lower v m n ↔ HistoryEnvelope C R cell L initial reached m n := by
  let qb := constantTrace C L _ q after
  let pb := constantTrace C L _ p before
  obtain ⟨v,digits,full⟩ := MarkedRationalEnvelope.rational_envelope L nd q p after.1 before.1 supp
  refine ⟨v,digits,fun m n => ⟨fun hit=>?_,fun hit=>?_⟩⟩
  · obtain ⟨a,b,bpos,sep,all⟩ := (full m n).mp hit
    refine ⟨a,b,bpos,sep,fun r s=> ?_⟩
    exact all r.counts s.counts r.total s.total
      (same_readings C O L qb (observedTrace C O R P F D L cell reached r))
      (same_readings C O L pb (observedTrace C O R P F D L cell initial s))
  · obtain ⟨a,b,bpos,sep,all⟩ := hit
    obtain ⟨T,t⟩ := all (historyTrace C O R P F D L cell reached qb) (historyTrace C O R P F D L cell initial pb)
    refine ⟨a,b,bpos,sep,T,fun k hk => ?_⟩
    let raw := RationalKL.finiteValue L q p after.1 before.1 ((cost_finite_iff L q p after.1).mpr supp)
    have reading : RationalKL.evaluate L q p after.1 before.1=some raw :=
      dite_eq_left ((cost_finite_iff L q p after.1).mpr supp)
    have stage : Clears L q p after.1 before.1 a b := t k hk
    rcases stage with bad|⟨bits,ev,cut⟩
    · cases reading.symm.trans bad
    · cases Option.some.inj (reading.symm.trans ev)
      rw [(digits k).1,(digits k).2]
      exact Nat.le_of_lt (cut_under_digit _ _ _ _ _ _ a b k cut)

/-- On an actual live mark, source-level alignment gives domination, including
the cases of prior-null cells anywhere in the covered partition. -/
theorem marked [DecidableEq X] (cell : X→E) (L : List X) (nd : L.Nodup) (sel : X→Bool)
    (c : K) (z : Mark R c) (cover : Partition B cell L B.top) (sub : Partition B cell (L.filter sel) z.val)
    (initial : ∀ i, History R c (cell i))
    (reached : ∀ i, History R (R.after c z.val z.property) (cell i)) :
    let p := MarkedAccounting.counts R rows cell c
    let q := MarkedAccounting.counts R rows cell (R.after c z.val z.property)
    ∃ (hq : 0<sumMass L q) (hp : 0<sumMass L p) (fin : (cost L q p).finite) (v : RealName),
      (∀ k, v.num k=upperNum (RationalKL.finiteValue L q p hq hp fin) k ∧
           v.den k=upperDen (RationalKL.finiteValue L q p hq hp fin) k) ∧
      ∀ m n, Lower v m n ↔ HistoryEnvelope C R cell L initial reached m n := by
  let p := MarkedAccounting.counts R rows cell c
  let q := MarkedAccounting.counts R rows cell (R.after c z.val z.property)
  have pre := source_row C O P R rows F D cell L c cover
  have post := source_row C O P R rows F D cell L (R.after c z.val z.property) cover
  have same := reached_sameLaw C O P R rows F D cell L sel c z cover sub
  have supp : Supported L q p := by
    intro i hi qi
    have on : 0<HardEvidenceProjection.restrict sel p i := by
      have h := same.2.2 i hi
      have pos : 0<sumMass L (HardEvidenceProjection.restrict sel p)*q i := Nat.mul_pos same.2.1 qi
      rw [h] at pos
      cases e : HardEvidenceProjection.restrict sel p i with
      | zero => rw [e,Nat.mul_zero] at pos; exact False.elim (Nat.lt_irrefl _ pos)
      | succ k => exact Nat.zero_lt_succ _
    cases e : sel i with
    | false => unfold HardEvidenceProjection.restrict at on; rw [e] at on; exact False.elim (Nat.lt_irrefl 0 on)
    | true => unfold HardEvidenceProjection.restrict at on; rw [e] at on; exact on
  exact ⟨post.1,pre.1,(cost_finite_iff L q p post.1).mpr supp,
    exact_rows C O P R F D cell L nd initial reached p q pre post supp⟩

end Edition.MarkedHistoryEnvelope
#print axioms Edition.MarkedHistoryEnvelope.HistoryEnvelope
#print axioms Edition.MarkedHistoryEnvelope.exact_rows
#print axioms Edition.MarkedHistoryEnvelope.marked
