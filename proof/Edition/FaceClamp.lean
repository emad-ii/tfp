import Edition.FaceNames

set_option genInjectivity false
namespace Edition.FaceClamp
open Optimization RealKLExtension FaceNames
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u} [DecidableEq X]

private def anchor (x : X) (s : Nat) (i : X) := if i=x then s else 0

/-- Reassign the mass of V to a chosen live atom, preserving the original grid. -/
def clamp (U V : List X) (x : X) (w : X → Nat) (i : X) :=
  pad U w i + anchor x (sumMass V w) i

private theorem addFour (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc,←Nat.add_assoc]

omit [DecidableEq X] in
private theorem sumPlus (L : List X) (f g : X → Nat) :
    sumMass L (fun i => f i+g i)=sumMass L f+sumMass L g := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change (f i+g i)+_ = (_+_)+(_+_)
    rw [ih,addFour]

private theorem anchorMass (L : List X) (distinct : L.Nodup) (x : X) (hx : x∈L) (s : Nat) :
    sumMass L (anchor x s) = s := by
  have eqn : sumMass L (anchor x s) = eventMass L (fun i => decide (i=x)) (fun _=>s) := by
    apply congrSum
    intro i _
    change (if i=x then s else 0) = (if decide (i=x) then s else 0)
    by_cases hi : i=x
    · rw [ite_eq_left hi,decide_eq_true hi,ite_eq_left rfl]
    · rw [ite_eq_right hi,decide_eq_false hi,ite_eq_right Bool.noConfusion]
  exact eqn.trans (InteriorKL.singleton_event L _ x distinct hx)

theorem total {U V : List X} (apart : ∀ i∈V, i∉U) (distinct : (U++V).Nodup)
    (x : X) (live : x∈U) (w : X → Nat) :
    sumMass (U++V) (clamp U V x w)=sumMass (U++V) w := by
  unfold clamp
  rw [sumPlus,pad_mass apart,anchorMass _ distinct _ (List.mem_append_left _ live),MixedLift.sumAppend]

omit [DecidableEq X] in
private theorem eventPlus (L : List X) (E : X → Bool) (f g : X → Nat) :
    eventMass L E (fun i => f i+g i)=eventMass L E f+eventMass L E g := by
  unfold eventMass
  apply Eq.trans _ (sumPlus L _ _)
  apply congrSum
  intro i _
  cases E i <;> rfl

private theorem eventAnchor (L : List X) (distinct : L.Nodup) (E : X → Bool)
    (x : X) (live : x∈L) (s : Nat) :
    eventMass L E (anchor x s) = (if E x then s else 0) := by
  apply Eq.trans _ (anchorMass L distinct x live _)
  apply congrSum
  intro i _
  by_cases eqn : i=x
  · cases eqn
    unfold anchor
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · unfold anchor
    rw [ite_eq_right eqn,ite_eq_right eqn]
    cases E i <;> rfl

theorem event {U V : List X} (apart : ∀ i∈V, i∉U) (distinct : (U++V).Nodup)
    (x : X) (live : x∈U) (w : X → Nat) (E : X → Bool) :
    eventMass (U++V) E (clamp U V x w) = eventMass U E w + (if E x then sumMass V w else 0) := by
  unfold clamp
  rw [eventPlus,pad_event apart,eventAnchor _ distinct _ _ (List.mem_append_left _ live)]

def pull (U : List X) (x : X) (E : X → Bool) (i : X) :=
  if FaceNames.contains (fun a b => decide (a=b)) i U then E i else E x

theorem pullEvent {U V : List X} (apart : ∀ i∈V, i∉U) (distinct : (U++V).Nodup)
    (x : X) (live : x∈U) (w : X → Nat) (E : X → Bool) :
    eventMass (U++V) E (clamp U V x w) = eventMass (U++V) (pull U x E) w := by
  rw [event apart distinct x live]
  unfold eventMass
  rw [MixedLift.sumAppend]
  have left := congrSum U (fun i => if pull U x E i then w i else 0) (fun i => if E i then w i else 0)
    (fun i hi => by unfold pull; rw [ite_eq_left (inside hi)])
  rw [left]
  apply congrArg (_+·)
  cases eqn : E x with
  | true =>
    change sumMass V w=_
    apply congrSum
    intro i hi
    unfold pull
    rw [ite_eq_right (outside (apart i hi)),eqn,ite_eq_left rfl]
  | false =>
    change 0=_
    apply Eq.symm
    apply MixedLift.sumZero
    intro i hi
    unfold pull
    rw [ite_eq_right (outside (apart i hi)),eqn,ite_eq_right Bool.noConfusion]

def name {U V : List X} (apart : ∀ i∈V, i∉U) (distinct : (U++V).Nodup)
    (x : X) (live : x∈U) (w : LawName (U++V)) : LawName (U++V) where
  counts k := clamp U V x (w.counts k)
  positive k := (total apart distinct x live _).symm ▸ w.positive k
  cauchy j := by
    obtain ⟨T,t⟩ := w.cauchy j
    refine ⟨T,fun i k hi hk E => ?_⟩
    rw [pullEvent apart distinct x live,pullEvent apart distinct x live,total apart distinct x live,total apart distinct x live]
    exact t i k hi hk (pull U x E)

theorem zero {U V : List X} (apart : ∀ i∈V, i∉U) (x : X) (live : x∈U)
    (w : X → Nat) : ∀ i∈V, clamp U V x w i = 0 := by
  intro i hi
  unfold clamp anchor
  rw [pad_zero apart w i hi,ite_eq_right (fun eqn : i=x => apart i hi (eqn.symm ▸ live))]

theorem live_ge {U V : List X} (x : X) (w : X → Nat) {i : X} (h : i∈U) :
    w i ≤ clamp U V x w i := by
  unfold clamp pad
  rw [ite_eq_left (inside h)]
  exact Nat.le_add_right _ _

private theorem near {h x L R S N : Nat} (l : L≤S) (r : R≤S) (small : S*h≤N) :
    CloseFraction h (x+L) N (x+R) N := by
  have one {l r : Nat} (le : l≤S) : ((x+l)*N)*h ≤ (x+r)*N*h+N*N := by
    have move (z : Nat) : (x+z)*N*h = x*N*h+z*h*N := by
      rw [Nat.mul_comm (x+z) N,Nat.mul_add,Nat.mul_comm N x,Nat.mul_comm N z,
        Nat.mul_comm (x*N+z*N) h,Nat.mul_add,Nat.mul_comm h (x*N),Nat.mul_comm h (z*N),
        mul_assoc z N h,Nat.mul_comm N h,←mul_assoc]
    rw [move,move]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.mul_le_mul_right _ le) small)) _) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  exact ⟨one l,one r⟩

/-- Vanishing mass of the *deleted part* is sufficient to represent the very
same full law along this exact-zero path. -/
theorem represents {U V : List X} (apart : ∀ i∈V, i∉U) (distinct : (U++V).Nodup)
    (x : X) (live : x∈U) (w : LawName (U++V))
    (null : ∀ h, ∃ T, ∀ k, T≤k → sumMass V (w.counts k)*h ≤ sumMass (U++V) (w.counts k)) :
    Represents (U++V) w (name apart distinct x live w).counts := by
  intro h
  obtain ⟨T,t⟩ := null h
  refine ⟨T,fun k hk E => ?_⟩
  change CloseFraction h _ _ (eventMass _ E (clamp _ _ _ _)) (sumMass _ (clamp _ _ _ _))
  rw [event apart distinct x live,total apart distinct x live]
  change CloseFraction h (sumMass (U++V) (fun i => if E i then w.counts k i else 0)) _ _ _
  rw [MixedLift.sumAppend]
  apply near (event_le_total V E _) _ (t k hk)
  cases E x
  · exact Nat.zero_le _
  · exact Nat.le_refl _

end Edition.FaceClamp

#print axioms Edition.FaceClamp.name
#print axioms Edition.FaceClamp.represents
#print axioms Edition.FaceClamp.live_ge
#print axioms Edition.FaceClamp.zero
