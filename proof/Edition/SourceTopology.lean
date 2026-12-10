import Edition.SourceApproximation
import Edition.RealKLExtension
set_option genInjectivity false

namespace Edition.SourceTopology
open Probability SourceApproximation RealKLExtension
open OperationalJoin (OrderLaws Box)
universe u
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)

private theorem mul_left_comm (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← Arithmetic.mul_assoc, Nat.mul_comm a b, Arithmetic.mul_assoc]

private theorem lower_margin {l L u U a A b B : Nat} (valid : 0<A) (hU : 0<U)
    (gap : l*U<u*L) (old : u*A≤a*U) (near : CloseFraction (L*U) a A b B) :
    l*B ≤ b*L := by
  have inter : (l*B)*(A*U) + A*B ≤ (b*L)*(A*U) + A*B := calc
    (l*B)*(A*U) + A*B = (l*U + 1)*(A*B) := by
      rw [Nat.succ_mul]
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
    _ ≤ (u*L)*(A*B) := Nat.mul_le_mul_right _ gap
    _ = (u*A)*(L*B) := by
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
    _ ≤ (a*U)*(L*B) := Nat.mul_le_mul_right _ old
    _ = (a*B)*(L*U) := by
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
    _ ≤ (b*A)*(L*U) + A*B := near.1
    _ = (b*L)*(A*U) + A*B := by
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_not_lt fun bad => Nat.not_lt_of_ge inter (Nat.add_lt_add_right bad _)) (Nat.mul_pos valid hU)

private theorem upper_margin {l L u U a A b B : Nat} (valid : 0<A) (hL : 0<L)
    (gap : l*U<u*L) (old : a*L≤l*A) (near : CloseFraction (L*U) a A b B) :
    b*U ≤ u*B := by
  have inter : (b*U)*(A*L) ≤ (u*B)*(A*L) := calc
    (b*U)*(A*L) = (b*A)*(L*U) := by
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
    _ ≤ (a*B)*(L*U) + A*B := near.2
    _ = (a*L)*(B*U) + A*B := by
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
    _ ≤ (l*A)*(B*U) + A*B := Nat.add_le_add_right (Nat.mul_le_mul_right _ old) _
    _ = (l*U+1)*(A*B) := by
      rw [Nat.succ_mul]
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
    _ ≤ (u*L)*(A*B) := Nat.mul_le_mul_right _ gap
    _ = (u*B)*(A*L) := by
      conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
      all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,mul_left_comm]
  exact Nat.le_of_mul_le_mul_right inter (Nat.mul_pos valid hL)

private theorem mark_gap {d l e u : Nat} (hl : l≤d+1) (hu : u≤e+1)
    (gap : C.lt (G.mark d l) (G.mark e u)) : l*(e+1)<u*(d+1) :=
  Nat.lt_of_not_ge fun contra => C.incompatible gap ((C.markedOrder e u d l hu hl).mpr contra)

include O in
/-- Transfer convergence in the original grid topology along vanishing
normalized coordinate error. Only the two strict-ray cases require an
estimate. Each uses the positive integer gap between two interior marks. -/
theorem transfer {x : S} {a b A B : Nat → Nat}
    (pa : ∀ k,0<A k) (pb : ∀ k,0<B k) (ha : ∀ k,a k≤A k) (hb : ∀ k,b k≤B k)
    (source : Approaches C x (fun k => point G (a k) (A k)))
    (close : ∀ j, ∃ T, ∀ k, T≤k → CloseFraction j (a k) (A k) (b k) (B k)) :
    Approaches C x (fun k => point G (b k) (B k)) := by
  intro W box
  induction box with
  | whole => exact ⟨0,fun _ _ => True.intro⟩
  | low v inside =>
    obtain ⟨d,l,hl,vl,lx⟩ := C.between inside
    obtain ⟨e,u,hu,lu,ux⟩ := C.between lx
    obtain ⟨s,above⟩ := source _ (.low _ ux)
    obtain ⟨t,near⟩ := close ((d+1)*(e+1))
    refine ⟨s+t,?_⟩
    intro k hk
    have old := (marked_le C (Nat.zero_lt_succ e) (pa k) hu (ha k)).mp
      (C.weak (above k (Nat.le_trans (Nat.le_add_right _ _) hk)))
    have bound := lower_margin (pa k) (Nat.zero_lt_succ e) (mark_gap C hl hu lu) old
      (near k (Nat.le_trans (Nat.le_add_left _ _) hk))
    exact O.lt_le vl ((marked_le C (Nat.zero_lt_succ d) (pb k) hl (hb k)).mpr bound)
  | high v inside =>
    obtain ⟨e,u,hu,xu,uv⟩ := C.between inside
    obtain ⟨d,l,hl,xl,lu⟩ := C.between xu
    obtain ⟨s,below⟩ := source _ (.high _ xl)
    obtain ⟨t,near⟩ := close ((d+1)*(e+1))
    refine ⟨s+t,?_⟩
    intro k hk
    have old := (marked_le C (pa k) (Nat.zero_lt_succ d) (ha k) hl).mp
      (C.weak (below k (Nat.le_trans (Nat.le_add_right _ _) hk)))
    have bound := upper_margin (pa k) (Nat.zero_lt_succ d) (mark_gap C hl hu lu) old
      (near k (Nat.le_trans (Nat.le_add_left _ _) hk))
    exact O.le_lt ((marked_le C (pb k) (Nat.zero_lt_succ e) (hb k) hu).mpr bound) uv
  | meet _ _ ihU ihV =>
    obtain ⟨s,hu⟩ := ihU
    obtain ⟨t,hv⟩ := ihV
    exact ⟨s+t,fun k hk => ⟨hu k (Nat.le_trans (Nat.le_add_right _ _) hk),
      hv k (Nat.le_trans (Nat.le_add_left _ _) hk)⟩⟩

end Edition.SourceTopology
#print axioms Edition.SourceTopology.transfer
