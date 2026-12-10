import Edition.InteriorKL
import Edition.MixedLift

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.FaceNames
open Optimization RealKLExtension MixedLift
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

theorem congrSum (L : List X) (f g : X → Nat) (h : ∀ i ∈ L, f i=g i) :
    sumMass L f = sumMass L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => change f x+_ = g x+_
                    rw [h x (.head _),ih (fun i hi => h i (.tail _ hi))]

private def mask (t : Bool) (n : Nat) := if t then n else 0
private theorem addMask (t : Bool) (a b : Nat) : mask t (a+b) = mask t a + mask t b := by
  cases t <;> rfl
private theorem timesMask (t : Bool) (a b : Nat) : mask t (a*b) = a * mask t b := by
  cases t <;> rfl

private theorem maskSum (L : List X) (f : X → Nat) (t : Bool) :
    sumMass L (fun i => mask t (f i)) = mask t (sumMass L f) := by
  induction L with
  | nil => cases t <;> rfl
  | cons i xs ih =>
    change mask t (f i) + _ = mask t (f i + sumMass xs f)
    rw [ih,addMask]

private theorem mapSum (U : List X) (f : Option X → Nat) :
    sumMass (U.map some) f = sumMass U (fun i => f (some i)) := by
  induction U with
  | nil => rfl
  | cons i xs ih => exact congrArg (f (some i)+·) ih

private theorem lcm (x y z : Nat) : x*(y*z)=y*(x*z) := by
  rw [←mul_assoc,Nat.mul_comm x y,mul_assoc]

private theorem lca (x y z : Nat) : x+(y+z)=y+(x+z) := by
  rw [←Nat.add_assoc,Nat.add_comm x y,Nat.add_assoc]

def contains (same : X → X → Bool) (i : X) (U : List X) : Bool :=
  U.foldr (fun x found => if same i x then true else found) false

theorem inside [DecidableEq X] {i : X} {U : List X} (hi : i ∈ U) : contains (fun a b => decide (a=b)) i U=true := by
  induction U with
  | nil => nomatch hi
  | cons x xs ih =>
    change (if decide (i=x) then true else contains (fun a b => decide (a=b)) i xs) = true
    by_cases e : i=x
    · exact ite_eq_left (decide_eq_true e)
    · rw [ite_eq_right (fun h => e (of_decide_eq_true h))]
      cases hi with
      | head => exact False.elim (e rfl)
      | tail _ h => exact ih h

theorem outside [DecidableEq X] {i : X} {U : List X} (hi : i ∉ U) : ¬ contains (fun a b => decide (a=b)) i U=true := by
  induction U with
  | nil => exact Bool.noConfusion
  | cons x xs ih =>
    have ne : i≠x := fun h => hi (h ▸ List.Mem.head _)
    change ¬(if decide (i=x) then true else contains (fun a b => decide (a=b)) i xs)=true
    rw [ite_eq_right (fun h => ne (of_decide_eq_true h))]
    exact ih (fun hm => hi (.tail _ hm))

private theorem addTimes (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem affine_one {j u A v B a b c : Nat} (a_le : a ≤ b)
    (h : u*B*j ≤ v*A*j+A*B) :
    (a*u+c*A)*(b*B)*j ≤ (a*v+c*B)*(b*A)*j+(b*A)*(b*B) := by
  let off := c*A*(b*B)*j
  calc
    _ = (a*b)*(u*B*j)+off := by
      unfold off
      conv => lhs; simp only [addTimes,Nat.mul_add,mul_assoc,lcm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lcm,Nat.mul_comm]
    _ ≤ (a*b)*(v*A*j+A*B)+off := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = (a*v+c*B)*(b*A)*j+(a*b)*(A*B) := by
      unfold off
      rw [Nat.mul_add]
      conv => lhs; simp only [addTimes,Nat.mul_add,mul_assoc,lcm,Nat.mul_comm,Nat.add_assoc,lca,Nat.add_comm]
      all_goals conv => rhs; simp only [addTimes,Nat.mul_add,mul_assoc,lcm,Nat.mul_comm,Nat.add_assoc,lca,Nat.add_comm]
    _ ≤ (a*v+c*B)*(b*A)*j+(b*A)*(b*B) := by
      rw [←shuffle b b A B]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a_le)) _

theorem affine_close {j u A v B a b c : Nat} (a_le : a ≤ b) (h : CloseFraction j u A v B) :
    CloseFraction j (a*u+c*A) (b*A) (a*v+c*B) (b*B) :=
  ⟨affine_one a_le h.1,(Nat.mul_comm (b*B) (b*A)) ▸
    affine_one (c:=c) a_le ((Nat.mul_comm A B) ▸ h.2)⟩

structure Lifted (U V : List X) (a b : Nat) (w : X → Nat) (f : Option X → Nat) : Prop where
  dummy : f none = b*sumMass (U++V) w + a*sumMass V w
  live : ∀ i ∈ U, f (some i) = a*w i

theorem total {U V : List X} {a b w f} (z : Lifted U V a b w f) :
    sumMass (alphabet U) f=(a+b)*sumMass (U++V) w := by
  change f none + sumMass (U.map some) f = _
  rw [z.dummy,mapSum,congrSum U _ _ z.live,mass_rescale,sumAppend,addTimes,Nat.mul_add]
  conv => lhs; simp only [Nat.mul_add,Nat.add_assoc,lca,Nat.add_comm]
  all_goals conv => rhs; simp only [Nat.mul_add,Nat.add_assoc,lca,Nat.add_comm]

def inputEvent [DecidableEq X] (U : List X) (E : Option X → Bool) (i : X) :=
  if contains (fun a b => decide (a=b)) i U then E (some i) else E none

theorem event [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U)
    {a b w f} (z : Lifted U V a b w f) (E : Option X → Bool) :
    eventMass (alphabet U) E f = a*eventMass (U++V) (inputEvent U E) w +
      mask (E none) b*sumMass (U++V) w := by
  let g := fun i => mask (inputEvent U E i) (w i)
  let r := fun i => mask (E (some i)) (w i)
  have hu : sumMass U g=sumMass U r := congrSum _ _ _ (fun i hi => by
    dsimp [g,r,inputEvent]
    rw [ite_eq_left (inside hi)])
  have hv : sumMass V g=mask (E none) (sumMass V w) := (congrSum V g _ (fun i hi => by
    dsimp [g,inputEvent]
    rw [ite_eq_right (outside (apart i hi))])).trans (maskSum V w (E none))
  have hm : sumMass (U.map some) (fun i => mask (E i) (f i)) = a*sumMass U r := by
    rw [mapSum]
    apply Eq.trans (congrSum U _ (fun i => a*r i) _)
    · exact mass_rescale U r a
    · intro i hi
      rw [z.live i hi,timesMask]
  change mask (E none) (f none) + sumMass (U.map some) (fun i => mask (E i) (f i)) =
    a*sumMass (U++V) g + _
  rw [hm,z.dummy,addMask, sumAppend U V g,hu,hv,Nat.mul_add]
  cases e : E none with
  | false => change 0 + 0 + _ = _ + a*0 + 0*_
             rw [Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
  | true => change b*sumMass (U++V) w + a*sumMass V w + a*sumMass U r = a*sumMass U r + a*sumMass V w + b*sumMass (U++V) w
            conv => lhs; simp only [Nat.mul_add,Nat.add_assoc,lca,Nat.add_comm]
            all_goals conv => rhs; simp only [Nat.mul_add,Nat.add_assoc,lca,Nat.add_comm]

theorem close [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U)
    {a b w f v g j} (z : Lifted U V a b w f) (y : Lifted U V a b v g)
    (h : CloseLaw (U++V) j w v) : CloseLaw (alphabet U) j f g := by
  intro E
  rw [event apart z,event apart y,total z,total y]
  exact affine_close (Nat.le_add_right _ _) (h (inputEvent U E))

def name [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U)
    {a b : Nat} (nonempty : 0<a+b) (v : LawName (U++V)) (f : Nat → Option X → Nat)
    (z : ∀ k, Lifted U V a b (v.counts k) (f k)) : LawName (alphabet U) where
  counts := f
  positive k := (total (z k)).symm ▸ Nat.mul_pos nonempty (v.positive k)
  cauchy j := by
    obtain ⟨T,h⟩ := v.cauchy j
    exact ⟨T,fun i k hi hk => close apart (z i) (z k) (h i k hi hk)⟩

theorem first_lift {U V : List X} (q : X → Nat) (z : ∀ i ∈ V, q i=0) :
    Lifted U V 1 2 q (first (sumMass (U++V) q) q) := by
  constructor
  · change 2*_ = 2*_ + 1*sumMass V q
    rw [sumZero V q z,Nat.mul_zero,Nat.add_zero]
  · intro i _
    exact (Nat.one_mul _).symm

theorem second_lift {U V : List X} (q : X → Nat) (z : ∀ i ∈ V, q i=0) :
    Lifted U V 2 1 q (second (sumMass (U++V) q) q) := by
  constructor
  · change _ = 1*sumMass (U++V) q + 2*sumMass V q
    rw [sumZero V q z,Nat.mul_zero,Nat.one_mul,Nat.add_zero]
    rfl
  · intro _ _
    rfl

theorem reference_lift (U V : List X) (p : X → Nat) :
    Lifted U V 1 2 p (reference U V p) := by
  constructor
  · change _+sumMass V p = _+1*sumMass V p
    rw [Nat.one_mul]
  · intro i _
    exact (Nat.one_mul _).symm

private theorem memberMap (U : List X) {i : X} (h : some i ∈ U.map some) : i ∈ U := by
  induction U with
  | nil => nomatch h
  | cons x xs ih =>
    cases h with
    | head => exact .head _
    | tail _ hm => exact .tail _ (ih hm)

theorem floor {U V : List X} {a b : Nat} {w : X → Nat} {f : Option X → Nat}
    (z : Lifted U V a b w f) (aPos : 0<a) (bPos : 0<b)
    {F : Nat} (fpos : 0<F) (liveFloor : ∀ i ∈ U, sumMass (U++V) w ≤ F*w i) :
    InteriorKL.Floors (alphabet U) ((a+b)*F) f := by
  intro i membership
  rw [total z,mul_assoc]
  apply Nat.mul_le_mul_left
  cases i with
  | none =>
    rw [z.dummy]
    exact Nat.le_trans (Nat.le_trans
      (Nat.le_mul_of_pos_left _ bPos) (Nat.le_add_right _ _))
      (Nat.le_mul_of_pos_left _ fpos)
  | some x =>
    have hm : some x ∈ U.map some := by
      cases membership with
      | tail _ h => exact h
    have hx := memberMap U hm
    rw [z.live x hx]
    exact Nat.le_trans (liveFloor x hx) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ aPos))

/-- Atoms absent from this list are assigned the exact count zero at every stage. -/
def pad [DecidableEq X] (U : List X) (q : X → Nat) (i : X) := if contains (fun a b => decide (a=b)) i U then q i else 0

theorem pad_zero [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U)
    (q : X → Nat) : ∀ i ∈ V, pad U q i=0 := fun i hi => ite_eq_right (outside (apart i hi))

theorem pad_mass [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U) (q : X → Nat) :
    sumMass (U++V) (pad U q) = sumMass U q := by
  rw [sumAppend,sumZero _ _ (pad_zero apart q),Nat.add_zero]
  exact congrSum _ _ _ (fun i hi => ite_eq_left (inside hi))

theorem pad_event [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U) (q : X → Nat)
    (E : X → Bool) : eventMass (U++V) E (pad U q) = eventMass U E q := by
  let g := fun i => mask (E i) (pad U q i)
  change sumMass (U++V) g = _
  rw [sumAppend,sumZero V g _,Nat.add_zero]
  · exact congrSum _ _ _ (fun i hi => congrArg (mask (E i)) (ite_eq_left (inside hi)))
  · intro i hi
    change mask (E i) _ = 0
    rw [pad_zero apart q i hi]
    cases E i <;> rfl

def padName [DecidableEq X] {U V : List X} (apart : ∀ i ∈ V, i ∉ U)
    (q : LawName U) : LawName (U++V) where
  counts k := pad U (q.counts k)
  positive k := (pad_mass apart _).symm ▸ q.positive k
  cauchy j := by
    obtain ⟨T,t⟩ := q.cauchy j
    refine ⟨T,fun i k hi hk E => ?_⟩
    rw [pad_event apart,pad_event apart,pad_mass apart,pad_mass apart]
    exact t i k hi hk E

end Edition.FaceNames

#print axioms Edition.FaceNames.affine_close
#print axioms Edition.FaceNames.event
#print axioms Edition.FaceNames.close
#print axioms Edition.FaceNames.name
#print axioms Edition.FaceNames.floor
#print axioms Edition.FaceNames.padName
