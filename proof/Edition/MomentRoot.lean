import Edition.UnmatchedBudget
import Edition.IntervalRealization

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.MomentRoot
open Optimization UnmatchedBudget Probability
open IntervalRealization (Probe Name NativeGrid NLE Same)
open Arithmetic (mul_assoc)

private theorem ac (a b c : Nat) : a+(b+c)=b+(a+c) := by
  rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]
private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]

private theorem plus_left (x y d : Nat) : d+x<d+y ↔ x<y :=
  ⟨fun h => Nat.lt_of_not_ge (fun rev => Nat.not_lt_of_ge (Nat.add_le_add_left rev d) h),
   fun h => Nat.add_lt_add_left h d⟩
private theorem plus_right (x y d : Nat) : x+d<y+d ↔ x<y :=
  ⟨fun h => Nat.lt_of_not_ge (fun rev => Nat.not_lt_of_ge (Nat.add_le_add_right rev d) h),
   fun h => Nat.add_lt_add_right h d⟩

/-- A rational tilt's mean lies below the entered cap iff its squared
multiplier is strictly below one half. -/
theorem moment_below (a b : Nat) :
    weightedSum atoms (counts a b) complexity<sumMass atoms (counts a b) ↔ a*a+a*a<b*b := by
  let x := a*a
  let y := a*b
  let z := b*b
  change z*0+(y*1+(x*2+(x*2+0)))<z+(y+(x+(x+0))) ↔ x+x<z
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero,Nat.add_zero,Nat.mul_succ x 1,Nat.mul_one,
    ac z y (x+x)]
  exact (plus_left _ _ y).trans (plus_right _ _ (x+x))

private theorem lower_square {a b d e : Nat} (dp : 0<d) (cmp : a*e≤b*d)
    (h : b*b+b*b<e*e) : a*a+a*a<d*d := by
  have m := Nat.mul_le_mul cmp cmp
  rw [shuffle a e a e,shuffle b d b d] at m
  have le := Nat.add_le_add m m
  have lt := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos dp dp)
  have dist (x y k : Nat) : (x+y)*k=x*k+y*k := by
    rw [Nat.mul_comm (x+y),Nat.mul_add,Nat.mul_comm k x,Nat.mul_comm k y]
  rw [dist] at lt
  have both := Nat.lt_of_le_of_lt le lt
  rw [←dist,Nat.mul_comm (e*e) (d*d)] at both
  exact Nat.lt_of_not_ge (fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_right (e*e) bad) both)

/-- The located threshold is constructed from the actual finite moment
tests and decidable natural arithmetic, with no root extraction. -/
def inverseCut : LocatedUnitCut where
  mem d n := n≤d+1 ∧ n*n+n*n<(d+1)*(d+1)
  atZero := ⟨by decide,by decide⟩
  bounded h := h.1
  lower d n e m hn cmp hi := ⟨hn,lower_square (Nat.zero_lt_succ _) cmp hi.2⟩
  located d n e m hn _ cmp := by
    cases Nat.lt_or_ge (n*n+n*n) ((d+1)*(d+1)) with
    | inl h => exact Or.inl ⟨hn,h⟩
    | inr no => exact Or.inr (fun hm => Nat.not_lt_of_ge no (lower_square (Nat.zero_lt_succ _)
        (Nat.le_of_lt cmp) hm.2))

theorem inverse_test (p : Probe) :
    inverseCut.mem p.row p.num ↔
      weightedSum atoms (counts p.num (p.row+1)) complexity<sumMass atoms (counts p.num (p.row+1)) :=
  ⟨fun h => (moment_below _ _).mpr h.2,fun h => ⟨p.valid,(moment_below _ _).mp h⟩⟩

def inverse (g : NativeGrid) : Name := IntervalRealization.fill g inverseCut

/-- The constructed interval point is exactly the least upper bound of
the marked rational multipliers whose actual computed mean is below 1. -/
theorem inverse_lub (g : NativeGrid) (v : Name) :
    NLE (inverse g) v ↔ ∀ p : Probe,
      weightedSum atoms (counts p.num (p.row+1)) complexity<sumMass atoms (counts p.num (p.row+1)) →
      NLE (g.mark p) v := by
  apply (IntervalRealization.fill_lub g inverseCut v).trans
  exact ⟨fun h p hp => h p ((inverse_test p).mpr hp),fun h p hp => h p ((inverse_test p).mp hp)⟩

theorem uniquely_determined (g : NativeGrid) (x : Name) :
    (∀ y, NLE x y ↔ ∀ p : Probe,
      weightedSum atoms (counts p.num (p.row+1)) complexity<sumMass atoms (counts p.num (p.row+1)) →
      NLE (g.mark p) y) ↔ Same x (inverse g) := by
  constructor
  · intro h
    exact ⟨(h _).mpr ((inverse_lub _ _).mp (fun _ hp => hp)),
      (inverse_lub _ _).mpr ((h _).mp (fun _ hp => hp))⟩
  · intro eq y
    exact (show NLE x y ↔ NLE (inverse g) y from
      ⟨fun xy p hp => xy p (eq.2 p hp),fun ry p hp => ry p (eq.1 p hp)⟩).trans (inverse_lub _ _)

end Edition.MomentRoot

#print axioms Edition.MomentRoot.moment_below
#print axioms Edition.MomentRoot.inverseCut
#print axioms Edition.MomentRoot.inverse_test
#print axioms Edition.MomentRoot.inverse
#print axioms Edition.MomentRoot.inverse_lub
#print axioms Edition.MomentRoot.uniquely_determined
