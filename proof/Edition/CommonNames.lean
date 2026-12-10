import Edition.RealKLExtension
namespace Edition.CommonNames
open RealKLExtension Optimization
open Arithmetic (mul_assoc)
universe u
variable {X : Type u}
private theorem left_comm (a b c : Nat) : a*(b*c) = b*(a*c) :=
  (mul_assoc a b c).symm.trans ((congrArg (·*c) (Nat.mul_comm a b)).trans (mul_assoc b a c))

private theorem dist_right (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem sum_eq {a b c d : Nat} (h : a=b) (k : c=d) : a+c=b+d :=
  (congrArg (·+c) h).trans (congrArg (b+·) k)

private theorem add_left_comm (a b c : Nat) : a+(b+c) = b+(a+c) :=
  (Nat.add_assoc a b c).symm.trans ((congrArg (·+c) (Nat.add_comm a b)).trans (Nat.add_assoc b a c))

private theorem triangle_half {x A y B z C h : Nat} (hB : 0<B)
    (l : x*B*(h+h) ≤ y*A*(h+h)+A*B) (r : y*C*(h+h) ≤ z*B*(h+h)+B*C) :
    x*C*h ≤ z*A*h+A*C := by
  have total : (x*C*(h+h))*B ≤ (z*A*(h+h)+A*C+A*C)*B := calc
    (x*C*(h+h))*B = (x*B*(h+h))*C := by
      conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ (y*A*(h+h)+A*B)*C := Nat.mul_le_mul_right _ l
    _ = y*C*(h+h)*A+(A*C)*B := by
      rw [dist_right]
      apply sum_eq
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
    _ ≤ (z*B*(h+h)+B*C)*A+(A*C)*B := Nat.add_le_add_right (Nat.mul_le_mul_right _ r) _
    _ = (z*A*(h+h)+A*C+A*C)*B := by
      rw [dist_right,dist_right,dist_right]
      apply congrArg (·+(A*C)*B)
      apply sum_eq
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
      ·
        conv => lhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
        all_goals conv => rhs; simp only [mul_assoc,left_comm,Nat.mul_comm]
  have bound := Nat.le_of_mul_le_mul_right total hB
  rw [Nat.mul_add,Nat.mul_add] at bound
  have join : (z*A*h+z*A*h)+A*C+A*C = (z*A*h+A*C)+(z*A*h+A*C) := by
    conv => lhs; simp only [Nat.add_assoc,add_left_comm,Nat.add_comm]
    all_goals conv => rhs; simp only [Nat.add_assoc,add_left_comm,Nat.add_comm]
  exact Nat.le_of_not_lt fun bad => Nat.not_lt_of_ge (join ▸ bound) (Nat.add_lt_add bad bad)

private theorem flip {x A y B h : Nat} (p : CloseFraction h x A y B) : CloseFraction h y B x A :=
  ⟨(Nat.mul_comm A B) ▸ p.2,(Nat.mul_comm A B) ▸ p.1⟩

private theorem triangle {x A y B z C h : Nat} (hB : 0<B)
    (l : CloseFraction (h+h) x A y B) (r : CloseFraction (h+h) y B z C) :
    CloseFraction h x A z C :=
  ⟨triangle_half hB l.1 r.1,(Nat.mul_comm C A) ▸ triangle_half hB (flip r).1 (flip l).1⟩

theorem represents_from_common (L : List X) (o z : LawName L) (Q : Nat → X→Nat)
    (oz : Represents L o z.counts) (oQ : Represents L o Q) : Represents L z Q := by
  intro h
  obtain ⟨a,ha⟩ := oz (h+h)
  obtain ⟨b,hb⟩ := oQ (h+h)
  refine ⟨a+b,fun k hk event => ?_⟩
  exact triangle (o.positive k) (flip (ha k (Nat.le_trans (Nat.le_add_right _ _) hk) event))
    (hb k (Nat.le_trans (Nat.le_add_left _ _) hk) event)

end Edition.CommonNames
#print axioms Edition.CommonNames.represents_from_common
