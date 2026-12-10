import Edition.BoundaryMaxEnt

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.UnmatchedBudget
open Optimization BoundaryMaxEnt
open Arithmetic (mul_assoc)

private theorem ac (a b c : Nat) : a+(b+c)=b+(a+c) := by
  rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]
private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem addTimes (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem parity (v : Nat) : (∃ n,v=n+n) ∨ (∃ n,v=(n+n)+1) := by
  induction v with
  | zero => exact Or.inl ⟨0,rfl⟩
  | succ v ih =>
    cases ih with
    | inl h => obtain ⟨j,e⟩ := h; exact Or.inr ⟨j,congrArg Nat.succ e⟩
    | inr h =>
      obtain ⟨j,e⟩ := h
      exact Or.inl ⟨j+1,(congrArg Nat.succ e).trans (congrArg Nat.succ (Nat.succ_add _ _).symm)⟩

private theorem double_neq_odd (x y : Nat) : x+x ≠ (y+y)+1 := by
  induction x generalizing y with
  | zero => exact Nat.noConfusion
  | succ x ih =>
    cases y with
    | zero => rw [Nat.succ_add]; exact fun eq => Nat.noConfusion (Nat.succ.inj eq)
    | succ y =>
      rw [Nat.succ_add,Nat.succ_add y]
      exact fun eq => ih y (Nat.succ.inj (Nat.succ.inj eq))

private theorem even_of_square {v n : Nat} (eq : v*v=n+n) : ∃ m,v=m+m := by
  cases parity v with
  | inl h => exact h
  | inr h =>
    obtain ⟨k,kk⟩ := h
    let A := (k+k)*(k+k+1)+k+k
    have odd : v*v=A+1 := by rw [kk,addTimes,Nat.one_mul]; exact (Nat.add_assoc _ _ _).symm.trans (by
      unfold A
      rw [Nat.add_assoc ((k+k)*(k+k+1)) k k])
    let t := k*(k+k+1)+k
    have evenA : A=t+t := by
      unfold A t
      rw [addTimes]
      conv => lhs; simp only [Nat.add_assoc,ac,Nat.add_comm]
      all_goals conv => rhs; simp only [Nat.add_assoc,ac,Nat.add_comm]
    exact False.elim (double_neq_odd n t (eq.symm.trans (odd.trans (congrArg (·+1) evenA))))

private theorem double_mul (a b : Nat) : (a+a)*(b+b)=(a*b+a*b)+(a*b+a*b) := by
  rw [addTimes,Nat.mul_add]

private theorem cancel_double {x y : Nat} (h : x+x=y+y) : x=y := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun bad => Nat.lt_irrefl _ (h ▸ Nat.add_lt_add bad bad))
  · exact Nat.le_of_not_lt (fun bad => Nat.lt_irrefl _ (h ▸ Nat.add_lt_add bad bad))

theorem no_rational_root (b : Nat) : 0<b → ∀ a, b*b≠a*a+a*a := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro pos a eq
    obtain ⟨k,ek⟩ := even_of_square eq
    have ka : k*k+k*k=a*a := cancel_double (by rw [←double_mul,←ek]; exact eq)
    obtain ⟨j,ej⟩ := even_of_square ka.symm
    have kp : 0<k := by
      cases k with
      | zero => rw [ek] at pos; exact False.elim (Nat.lt_irrefl 0 pos)
      | succ k => exact Nat.zero_lt_succ _
    have bound : k<b := ek.symm ▸ Nat.lt_add_of_pos_right kp
    apply ih k bound kp j
    exact cancel_double (ka.trans ((congrArg (fun x => x*x) ej).trans (double_mul j j)))

def complexity : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Geometric-tilt counts for the positive rational multiplier a/b on
complexities 0,1,2,2, after multiplying all four masses by b². -/
def counts (a b : Nat) : Nat → Nat
  | 0 => b*b
  | 1 => a*b
  | _ => a*a

def atoms : List Nat := [0,1,2,3]

private theorem cancel_right {x y : Nat} (z : Nat) (h : x+z=y+z) : x=y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.succ.inj h)

private theorem cancel_left {x y : Nat} (z : Nat) (h : z+x=z+y) : x=y :=
  cancel_right z ((Nat.add_comm x z).trans (h.trans (Nat.add_comm z y)))

theorem calibration_iff (a b : Nat) :
    weightedSum atoms (counts a b) complexity=sumMass atoms (counts a b) ↔ b*b=a*a+a*a := by
  let x := a*a
  let y := a*b
  let z := b*b
  change z*0+(y*1+(x*2+(x*2+0)))=z+(y+(x+(x+0))) ↔ z=x+x
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero,Nat.add_zero,Nat.mul_succ x 1,Nat.mul_one]
  have perm : z+(y+(x+x))=y+((z+(x+x))) := ac _ _ _
  rw [perm]
  exact ⟨fun e => (cancel_right _ (cancel_left _ e)).symm,fun e => e ▸ rfl⟩

/-- The entered mean 1 is strictly between 0 and the uniform mean 5/4;
it is feasible with finite cost. No positive rational tilt multiplier
has this mean. This identifies an exact missing real number. -/
theorem rational_multiplier_fails :
    (∃ q, Budget atoms complexity 1 1 q) ∧
    (weightedSum atoms (fun _ => 1) complexity > sumMass atoms (fun _ => 1)) ∧
    ∀ a b, 0<b → weightedSum atoms (counts a b) complexity≠sumMass atoms (counts a b) := by
  refine ⟨⟨counts 1 2,⟨by decide,by decide⟩⟩,by decide,?_⟩
  exact fun a b hp eq => no_rational_root b hp a ((calibration_iff a b).mp eq)

end Edition.UnmatchedBudget

#print axioms Edition.UnmatchedBudget.no_rational_root
#print axioms Edition.UnmatchedBudget.complexity
#print axioms Edition.UnmatchedBudget.counts
#print axioms Edition.UnmatchedBudget.atoms
#print axioms Edition.UnmatchedBudget.calibration_iff
#print axioms Edition.UnmatchedBudget.rational_multiplier_fails
