import Edition.MarkedSupportOrder
set_option genInjectivity false

namespace Edition.MarkedRationalEnvelope
open Optimization RealKLExtension InteriorKL MarkedSupportOrder MixedFace SmoothingLimit BoundaryEnvelope
universe u
variable {X : Type u}

private theorem nud {U V : List X} (nd : (U++V).Nodup) : U.Nodup := by
  induction U with
  | nil => exact .nil
  | cons i xs ih =>
    cases nd with
    | cons apart rest => exact .cons (fun j h=>apart j (List.mem_append_left V h)) (ih rest)

private theorem represent {A B : List X} (o : A.Perm B) (q : X→Nat) (Q : Nat→X→Nat) (ha hb)
    (h : Represents B (constantName B q hb) Q) : Represents A (constantName A q ha) Q := by
  intro j
  obtain ⟨T,t⟩ := h j
  refine ⟨T,fun k hk e => ?_⟩
  have on := t k hk e
  change CloseFraction j (sumMass A _) (sumMass A q) (sumMass A _) (sumMass A (Q k))
  rw [mass o,mass o,mass o,mass o]
  exact on

theorem clears_perm {A B : List X} (o : A.Perm B) (q p : X→Nat) (hq hp hq' hp' : _) (m n:Nat)
    (h : Clears A q p hq hp m n) : Clears B q p hq' hp' m n := by
  unfold Clears at h ⊢
  rw [←MarkedSupportOrder.evaluate o q p hq hp hq' hp']
  exact h

/-- Every supported rational pair on the originally ordered finite set of
cells has the native boundary lower envelope. Its digits are the actual
unsorted finite evaluator's readings. The zero pattern is computed. -/
theorem rational_envelope [DecidableEq X] (L : List X) (nd : L.Nodup)
    (q p : X→Nat) (hq : 0<sumMass L q) (hp : 0<sumMass L p) (supp : Supported L q p) :
    let raw := RationalKL.finiteValue L q p hq hp ((cost_finite_iff L q p hq).mpr supp)
    ∃ v : RealName, (∀ k, v.num k=upperNum raw k ∧ v.den k=upperDen raw k) ∧
      ∀ m n, Lower v m n ↔ LowerEnvelope (constantName L q hq) (constantName L p hp) m n := by
  let a := fun i=> decide (0<q i)
  let U := L.filter a
  let V := L.filter (fun i=> !(a i))
  have o : (U++V).Perm L := sorted L a
  have nq : 0<sumMass (U++V) q := (mass o q).symm ▸ hq
  have np : 0<sumMass (U++V) p := (mass o p).symm ▸ hp
  have live (i) (hi:i∈U) : 0<q i := of_decide_eq_true (selected L a hi)
  have dead (i) (hi:i∈V) : q i=0 := by
    have h : (!(a i)) = true := selected L _ hi
    cases e : q i with
    | zero => rfl
    | succ k =>
      have pos : a i=true := decide_eq_true (e ▸ Nat.zero_lt_succ k)
      rw [pos] at h
      cases h
  have apart (i) (hi:i∈V) : i∉U := fun m=>Nat.lt_irrefl 0 ((dead i hi) ▸ live i m)
  let F := sumMass (U++V) q + sumMass (U++V) p
  let z : Face U V := {
    q := constantName _ q nq
    p := constantName _ p np
    zero := fun _ i h=>dead i h
    F := F
    fpos := Nat.lt_of_lt_of_le nq (Nat.le_add_right _ _)
    qfloor := fun _ i h=>Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right F (live i h))
    pfloor := fun _ i h=>Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right F
      (supp i (mem_to o (List.mem_append_left V h)) (live i h))) }
  have nd' := nodup_to o.symm nd
  let ud := nud nd'
  let v := MixedKL.value apart ud z
  have val (k:Nat) : actual z k = RationalKL.finiteValue L q p hq hp ((cost_finite_iff L q p hq).mpr supp) :=
    MarkedSupportOrder.value o q p _ _ _ _ _ _
  refine ⟨v,fun k=>⟨congrArg (upperNum · k) (val k),congrArg (upperDen · k) (val k)⟩,fun m n=> ?_⟩
  have inside := BoundaryEnvelope.exact apart ud nd' z.q z.p z
    (fun h=>let ⟨T,t⟩ := z.q.cauchy h; ⟨T,fun k hk=>t k k hk hk⟩)
    (fun h=>let ⟨T,t⟩ := z.p.cauchy h; ⟨T,fun k hk=>t k k hk hk⟩) m n
  apply inside.trans
  constructor
  · rintro ⟨b,c,cp,sep,all⟩
    refine ⟨b,c,cp,sep,fun Q P hQ hP cq cp' => ?_⟩
    have mq (k) := (mass o (Q k)).symm ▸ hQ k
    have mp (k) := (mass o (P k)).symm ▸ hP k
    obtain ⟨T,t⟩ := all Q P mq mp (represent o q Q _ _ cq) (represent o p P _ _ cp')
    exact ⟨T,fun k hk=>clears_perm o _ _ _ _ _ _ _ _ (t k hk)⟩
  · rintro ⟨b,c,cp,sep,all⟩
    refine ⟨b,c,cp,sep,fun Q P hQ hP cq cp' => ?_⟩
    have mq (k) := (mass o (Q k)) ▸ hQ k
    have mp (k) := (mass o (P k)) ▸ hP k
    obtain ⟨T,t⟩ := all Q P mq mp (represent o.symm q Q _ _ cq) (represent o.symm p P _ _ cp')
    exact ⟨T,fun k hk=>clears_perm o.symm _ _ _ _ _ _ _ _ (t k hk)⟩

end Edition.MarkedRationalEnvelope
#print axioms Edition.MarkedRationalEnvelope.rational_envelope
