import Edition.MixedFace
import Edition.FaceClamp

set_option genInjectivity false
namespace Edition.FaceRecovery
open Optimization RealKLExtension MixedFace
universe u
variable {X : Type u} [DecidableEq X]

/-- Select the first admissible stage on a finite initial segment; subsequent
stages retain their original indices. -/
private def idx (A k : Nat) := if A ≤ k then k else A
private theorem later (A k : Nat) : A ≤ idx A k := by
  unfold idx
  split
  next h => exact h
  next => exact Nat.le_refl _
private theorem current (A k : Nat) (h : A ≤ k) : idx A k = k := ite_eq_left h

omit [DecidableEq X] in
private def tail {L : List X} (A : Nat) (w : LawName L) : LawName L where
  counts k := w.counts (idx A k)
  positive k := w.positive _
  cauchy h := by
    obtain ⟨T,t⟩ := w.cauchy h
    refine ⟨A+T,fun i j hi hj => ?_⟩
    rw [current A i (Nat.le_trans (Nat.le_add_right A T) hi),current A j (Nat.le_trans (Nat.le_add_right A T) hj)]
    exact t i j (Nat.le_trans (Nat.le_add_left T A) hi) (Nat.le_trans (Nat.le_add_left T A) hj)

omit [DecidableEq X] in
private theorem tailApproaches {L : List X} {w v : LawName L} (A : Nat)
    (r : Represents L w v.counts) : Represents L w (tail A v).counts := by
  intro h
  obtain ⟨T,t⟩ := r h
  refine ⟨A+T,fun k hk => ?_⟩
  change CloseLaw L h _ (v.counts (idx A k))
  rw [current A k (Nat.le_trans (Nat.le_add_right A T) hk)]
  exact t k (Nat.le_trans (Nat.le_add_left T A) hk)

omit [DecidableEq X] in
private theorem own {L : List X} (w : LawName L) : Represents L w w.counts :=
  fun _ => ⟨0,fun _ _ _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

private theorem collect (U : List X) {L : List X} (distinct : L.Nodup) (included : ∀ i∈U,i∈L)
    (w : LawName L) (charged : ∀ i∈U,PositiveLimit L (fun j => decide (j=i)) w.counts) :
    ∃ F A : Nat, 0<F ∧ ∀ k, A≤k → ∀ i∈U, sumMass L (w.counts k) ≤ F*w.counts k i := by
  induction U with
  | nil => exact ⟨1,0,Nat.zero_lt_one,fun _ _ _ hi => nomatch hi⟩
  | cons x xs ih =>
    obtain ⟨d,T,t⟩ := charged x (.head _)
    obtain ⟨F,A,fpos,f⟩ := ih (fun i hi => included i (.tail _ hi)) (fun i hi => charged i (.tail _ hi))
    refine ⟨d+F,T+A,Nat.lt_of_lt_of_le fpos (Nat.le_add_left _ _),fun k hk i hi => ?_⟩
    cases hi with
    | head =>
      have h := t k (Nat.le_trans (Nat.le_add_right T A) hk)
      rw [InteriorKL.singleton_event _ _ x distinct (included x (.head _)),Nat.mul_comm] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    | tail _ hm =>
      exact Nat.le_trans (f k (Nat.le_trans (Nat.le_add_left A T) hk) _ hm)
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- A real name with witnessed positive candidate/reference mass on U and
vanishing candidate mass on V has a synchronized, exactly supported recovery
path. The reference path may carry any mass on V. -/
theorem prepare {U V : List X} (apart : ∀ i∈V, i∉U) (distinct : (U++V).Nodup)
    (x : X) (live : x∈U) (q p : LawName (U++V))
    (qpos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) q.counts)
    (ppos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) p.counts)
    (qnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass V (q.counts k)*h ≤ sumMass (U++V) (q.counts k)) :
    ∃ z : Face U V, Represents (U++V) q z.q.counts ∧ Represents (U++V) p z.p.counts ∧
      (∀ i, (∀ k, p.counts k i=0) → ∀ k, z.p.counts k i=0) ∧
      (∃ A, ∀ k, A≤k → z.p.counts k = p.counts k) := by
  let r := FaceClamp.name apart distinct x live q
  let sub := fun i (hi : i∈U) => List.mem_append_left V hi
  obtain ⟨F,A,fpos,f⟩ := collect U distinct sub q qpos
  obtain ⟨G,B,_,g⟩ := collect U distinct sub p ppos
  let T := A+B
  let z : Face U V :=
    { q := tail T r, p := tail T p, F := F+G, fpos := Nat.lt_of_lt_of_le fpos (Nat.le_add_right _ _)
      zero := fun k => FaceClamp.zero apart x live (q.counts (idx T k))
      qfloor := by
        intro k i hi
        change sumMass (U++V) (FaceClamp.clamp U V x (q.counts (idx T k))) ≤ (F+G)*FaceClamp.clamp U V x (q.counts (idx T k)) i
        rw [FaceClamp.total apart distinct x live]
        exact Nat.le_trans (f _ (Nat.le_trans (Nat.le_add_right A B) (later T k)) i hi)
          (Nat.mul_le_mul (Nat.le_add_right _ _) (FaceClamp.live_ge x _ hi))
      pfloor := fun k i hi => Nat.le_trans (g _ (Nat.le_trans (Nat.le_add_left B A) (later T k)) i hi)
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) }
  exact ⟨z,tailApproaches T (FaceClamp.represents apart distinct x live q qnull),
     tailApproaches T (own p),(fun _ h k => h (idx T k)),T,fun k hk => congrArg p.counts (current T k hk)⟩

theorem clamped_reference {L R W : List X} (split : R++W=L) (apart : ∀ i∈W, i∉R)
    (distinct : L.Nodup) (x : X) (live : x∈R) (p : LawName L)
    (null : ∀ h, ∃ T, ∀ k, T≤k → sumMass W (p.counts k)*h ≤ sumMass L (p.counts k)) :
    ∃ r : LawName L, Represents L p r.counts ∧ (∀ k i, i∈W → r.counts k i=0) ∧
      (∀ i∈R, PositiveLimit L (fun j => decide (j=i)) p.counts →
        PositiveLimit L (fun j => decide (j=i)) r.counts) := by
  cases split
  let r := FaceClamp.name apart distinct x live p
  refine ⟨r,FaceClamp.represents apart distinct x live p null,
    fun k => FaceClamp.zero apart x live (p.counts k),fun i hi pos => ?_⟩
  obtain ⟨d,A,a⟩ := pos
  refine ⟨d,A,fun k hk => ?_⟩
  have hm : i∈R++W := List.mem_append_left W hi
  have h := a k hk
  rw [InteriorKL.singleton_event _ _ _ distinct hm] at h
  rw [InteriorKL.singleton_event _ _ _ distinct hm]
  change sumMass _ (FaceClamp.clamp R W x (p.counts k)) ≤ FaceClamp.clamp R W x (p.counts k) i*d
  rw [FaceClamp.total apart distinct x live]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (FaceClamp.live_ge x _ hi))

/-- The reference can have its own larger active support R; both original
input names may have nonzero rational residues on common-null cells. -/
theorem prepare_both {U V R W : List X} (split : R++W=U++V)
    (qApart : ∀ i∈V,i∉U) (pApart : ∀ i∈W,i∉R) (inside : ∀ i∈U,i∈R)
    (distinct : (U++V).Nodup) (x : X) (hx : x∈U) (q p : LawName (U++V))
    (qpos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) q.counts)
    (ppos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) p.counts)
    (qnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass V (q.counts k)*h ≤ sumMass (U++V) (q.counts k))
    (pnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass W (p.counts k)*h ≤ sumMass (U++V) (p.counts k)) :
    ∃ z : Face U V, Represents (U++V) q z.q.counts ∧ Represents (U++V) p z.p.counts ∧
      ∀ k i, i∈W → z.p.counts k i=0 := by
  obtain ⟨r,pr,rzero,rpos⟩ := clamped_reference split pApart distinct x (inside x hx) p pnull
  obtain ⟨z,zq,_,zero,A,same⟩ := prepare qApart distinct x hx q r qpos
    (fun i hi => rpos i (inside i hi) (ppos i hi)) qnull
  refine ⟨z,zq,?_,fun k i hi => zero i (fun l => rzero l i hi) k⟩
  intro h
  obtain ⟨B,b⟩ := pr h
  refine ⟨A+B,fun k hk => ?_⟩
  rw [same k (Nat.le_trans (Nat.le_add_right A B) hk)]
  exact b k (Nat.le_trans (Nat.le_add_left B A) hk)

end Edition.FaceRecovery

#print axioms Edition.FaceRecovery.prepare
#print axioms Edition.FaceRecovery.clamped_reference
#print axioms Edition.FaceRecovery.prepare_both
