import Edition.FaceRecovery
import Edition.AffineCauchy

set_option genInjectivity false
namespace Edition.MixedKL
open RealKLExtension InteriorKL Optimization MixedFace MixedLift
universe u
variable {X : Type u} [DecidableEq X]

omit [DecidableEq X] in
private theorem uniqueOption {i : Option X} {U : List X} (h : i∈U.map some) :
    ∃ x, i=some x ∧ x∈U := by
  induction U with
  | nil => nomatch h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨x,rfl,.head _⟩
    | tail _ hm => obtain ⟨j,e,m⟩ := ih hm; exact ⟨j,e,.tail _ m⟩

omit [DecidableEq X] in
theorem distinctAlphabet (U : List X) (h : U.Nodup) : (alphabet U).Nodup := by
  have mapd : (U.map some).Nodup := by
    induction U with
    | nil => exact .nil
    | cons x xs ih =>
      cases h with
      | cons apart rest =>
        refine .cons (fun i hi => ?_) (ih rest)
        obtain ⟨j,e,mem⟩ := uniqueOption hi
        cases e
        exact fun eqn => apart j mem (Option.some.inj eqn)
  exact .cons (fun i hi => by obtain ⟨j,e,_⟩ := uniqueOption hi; cases e; exact nofun) mapd

omit [DecidableEq X] in
private theorem originalGrowth {U V : List X} (z : Face U V) (k : Nat) :
    2^k ≤ upperDen (actual z k) k := Nat.le_mul_of_pos_left _ (z.q.positive k)

/-- The numerator and denominator are literally the original evaluator's upper
reading at each stage and at that stage's dyadic precision. -/
def value {U V : List X} (apart : ∀ i∈V,i∉U) (distinct : U.Nodup) (z : Face U V) : RealName where
  num k := upperNum (actual z k) k
  den k := upperDen (actual z k) k
  positive k := Nat.mul_pos (z.q.positive k) (Nat.pow_pos (by decide))
  cauchy := by
    let b := fun k => upperNum (stage (interior₁ apart z) k) k
    let c := fun k => upperNum (stage (interior₂ apart z) k) k
    apply AffineCauchy.cauchy b c
    · intro h
      obtain ⟨T,t⟩ := (realKL _ (distinctAlphabet U distinct) (interior₁ apart z)).cauchy h
      refine ⟨T,fun i j hi hj => ?_⟩
      rw [←den₁ apart z,←den₁ apart z]
      exact t i j hi hj
    · intro h
      obtain ⟨T,t⟩ := (realKL _ (distinctAlphabet U distinct) (interior₂ apart z)).cauchy h
      refine ⟨T,fun i j hi hj => ?_⟩
      rw [←den₂ apart z,←den₂ apart z]
      exact t i j hi hj
    · exact fun k => (stage_enclosure apart z k).1
    · exact fun k => (stage_enclosure apart z k).2
    · exact originalGrowth z

/-- The recovery readings are exact old-evaluator digits, including on
constant rational faces. This asserts equality of the computational reading. -/
theorem exact_reading {U V : List X} (apart : ∀ i∈V,i∉U) (distinct : U.Nodup)
    (z : Face U V) (k : Nat) :
    RationalKL.evaluate (U++V) (z.q.counts k) (z.p.counts k) (z.q.positive k) (z.p.positive k) =
        some (actual z k) ∧
    (value apart distinct z).num k = upperNum (actual z k) k ∧
    (value apart distinct z).den k = upperDen (actual z k) k :=
  ⟨stage_evaluate z k,rfl,rfl⟩

omit [DecidableEq X] in
private theorem initialDistinct (U V : List X) (h : (U++V).Nodup) : U.Nodup := by
  induction U with
  | nil => exact .nil
  | cons x xs ih =>
    cases h with
    | cons apart rest => exact .cons (fun j hj => apart j (List.mem_append_left V hj)) (ih rest)

/-- Recovery for two arbitrary real input names with a stated finite support
partition. A positive reference outside the candidate support is allowed. -/
theorem recovery {U V R W : List X} (split : R++W=U++V)
    (qApart : ∀ i∈V,i∉U) (pApart : ∀ i∈W,i∉R) (inside : ∀ i∈U,i∈R)
    (distinct : (U++V).Nodup) (x : X) (hx : x∈U) (q p : LawName (U++V))
    (qpos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) q.counts)
    (ppos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) p.counts)
    (qnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass V (q.counts k)*h ≤ sumMass (U++V) (q.counts k))
    (pnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass W (p.counts k)*h ≤ sumMass (U++V) (p.counts k)) :
    ∃ (z : Face U V) (a : RealName),
      Represents (U++V) q z.q.counts ∧ Represents (U++V) p z.p.counts ∧
      (∀ k i, i∈W → z.p.counts k i=0) ∧
      (∀ k, RationalKL.evaluate (U++V) (z.q.counts k) (z.p.counts k) (z.q.positive k) (z.p.positive k) =
        some (actual z k) ∧ a.num k = upperNum (actual z k) k ∧ a.den k = upperDen (actual z k) k) := by
  obtain ⟨z,hq,hp,hzero⟩ := FaceRecovery.prepare_both split qApart pApart inside distinct x hx q p qpos ppos qnull pnull
  let ud := initialDistinct U V distinct
  exact ⟨z,value qApart ud z,hq,hp,hzero,exact_reading qApart ud z⟩

private theorem paired {U V : List X} (apart : ∀ i∈V,i∉U) {a b : Nat}
    {v w : LawName (U++V)} {f g : LawName (alphabet U)}
    (z : ∀ k, FaceNames.Lifted U V a b (v.counts k) (f.counts k))
    (y : ∀ k, FaceNames.Lifted U V a b (w.counts k) (g.counts k))
    (near : Represents (U++V) v w.counts) : Represents (alphabet U) f g.counts := by
  intro h
  obtain ⟨T,t⟩ := near h
  exact ⟨T,fun k hk => FaceNames.close apart (z k) (y k) (t k hk)⟩

/-- Independently represented candidate and reference recovery laws give the
same real on the fixed support face. The total grids may vary independently. -/
theorem independent {U V : List X} (apart : ∀ i∈V,i∉U) (distinct : U.Nodup) (z w : Face U V)
    (cq : Represents (U++V) z.q w.q.counts) (cp : Represents (U++V) z.p w.p.counts) :
    SameReal (value apart distinct z) (value apart distinct w) := by
  have dp : Represents (alphabet U) (driver apart z) (driver apart w).counts :=
    paired apart (fun k => FaceNames.reference_lift U V (z.p.counts k))
      (fun k => FaceNames.reference_lift U V (w.p.counts k)) cp
  have dq₁ : Represents (alphabet U) (candidate₁ apart z) (candidate₁ apart w).counts :=
    paired apart (fun k => FaceNames.first_lift _ (z.zero k)) (fun k => FaceNames.first_lift _ (w.zero k)) cq
  have dq₂ : Represents (alphabet U) (candidate₂ apart z) (candidate₂ apart w).counts :=
    paired apart (fun k => FaceNames.second_lift _ (z.zero k)) (fun k => FaceNames.second_lift _ (w.zero k)) cq
  let b := fun (z : Face U V) k => upperNum (stage (interior₁ apart z) k) k
  let c := fun (z : Face U V) k => upperNum (stage (interior₂ apart z) k) k
  let d := fun (z : Face U V) k => upperNum (actual z k) k
  let u := fun (z : Face U V) k => upperDen (actual z k) k
  apply AffineCauchy.agree (b z) (c z) (d z) (u z) (b w) (c w) (d w) (u w)
  · intro h
    obtain ⟨T,t⟩ := independent_names _ (distinctAlphabet U distinct) (interior₁ apart z) (interior₁ apart w) dq₁ dp h
    refine ⟨T,fun k hk => ?_⟩
    change CloseFraction h _ (3*upperDen (actual z k) k) _ (3*upperDen (actual w k) k)
    rw [←den₁ apart z,←den₁ apart w]
    exact t k hk
  · intro h
    obtain ⟨T,t⟩ := independent_names _ (distinctAlphabet U distinct) (interior₂ apart z) (interior₂ apart w) dq₂ dp h
    refine ⟨T,fun k hk => ?_⟩
    change CloseFraction h _ (3*upperDen (actual z k) k) _ (3*upperDen (actual w k) k)
    rw [←den₂ apart z,←den₂ apart w]
    exact t k hk
  · exact fun k => (stage_enclosure apart z k).1
  · exact fun k => (stage_enclosure apart z k).2
  · exact fun k => (stage_enclosure apart w k).1
  · exact fun k => (stage_enclosure apart w k).2
  · exact originalGrowth z
  · exact originalGrowth w

end Edition.MixedKL

#print axioms Edition.MixedKL.distinctAlphabet
#print axioms Edition.MixedKL.value
#print axioms Edition.MixedKL.exact_reading
#print axioms Edition.MixedKL.recovery
#print axioms Edition.MixedKL.independent
