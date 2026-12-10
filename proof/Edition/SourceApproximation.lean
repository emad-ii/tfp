import Edition.CalibratedContinuity
import Edition.RealKLExtension
set_option genInjectivity false

namespace Edition.SourceApproximation
open Probability
open OperationalJoin (OrderLaws Box)
open RealKLExtension Optimization
universe u v
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)

/-- Value on the original grid of a rational frequency with positive total.
The zero-total case is excluded at each use. -/
def point (G : Grid S) (n : Nat) : Nat → S
  | 0 => G.bottom
  | d+1 => G.mark d n

theorem count_le {X : Type v} (q : X → Nat) {i : X} {xs : List X} (hi : i ∈ xs) :
    q i ≤ sumMass xs q := by
  induction hi with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem marked_le {A B a b : Nat} (pa : 0<A) (pb : 0<B) (ha : a≤A) (hb : b≤B) :
    C.le (point G a A) (point G b B) ↔ a*B ≤ b*A := by
  cases A with
  | zero => exact (Nat.lt_irrefl _ pa).elim
  | succ d =>
    cases B with
    | zero => exact (Nat.lt_irrefl _ pb).elim
    | succ e => exact C.markedOrder _ _ _ _ ha hb

/-- The only approximation input is eventual membership in each relative
order neighborhood of an actual source observation. -/
def Approaches (x : S) (read : Nat → S) : Prop :=
  ∀ U, Box C x U → ∃ T, ∀ k, T≤k → U (read k)

theorem unique {x y : S} {r : Nat → S} (hx : Approaches C x r) (hy : Approaches C y r) : x=y := by
  have weak {x y} (h : Approaches C x r) (j : Approaches C y r) : C.le x y := by
    apply C.closedOrder
    intro bad
    obtain ⟨_,_,_,l,u⟩ := C.between bad
    obtain ⟨a,atA⟩ := h _ (.low _ u)
    obtain ⟨b,atB⟩ := j _ (.high _ l)
    exact C.incompatible (atA (a+b) (Nat.le_add_right a b)) (C.weak (atB (a+b) (Nat.le_add_left b a)))
  exact C.antisymm (weak hx hy) (weak hy hx)

private theorem commLeft (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [←Arithmetic.mul_assoc, Nat.mul_comm a b, Arithmetic.mul_assoc]

private theorem addMul (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem ticks {a b A B t lo hi : Nat} (loB : lo*B ≤ b*(3*t)) (aHi : a*(3*t) ≤ hi*A)
    (width : hi≤lo+3) : (a*B)*t ≤ (b*A)*t + A*B := by
  have u := Nat.le_trans (Nat.mul_le_mul_right B aHi)
    (Nat.mul_le_mul_right B (Nat.mul_le_mul_right A width))
  have v := Nat.mul_le_mul_right A loB
  have e : 3*((a*B)*t) = (a*(3*t))*B := by
    conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,commLeft]
    all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,commLeft]
  have f : ((lo+3)*A)*B = (lo*B)*A + 3*(A*B) := by
    rw [addMul,addMul]
    conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,commLeft]
    all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,commLeft]
  have g : (b*(3*t))*A + 3*(A*B) = 3*((b*A)*t + A*B) := by
    rw [Nat.mul_add]
    conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,commLeft]
    all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,commLeft]
  exact Nat.le_of_mul_le_mul_left (e.symm ▸ g ▸ Nat.le_trans u (f.symm ▸ Nat.add_le_add_right v _))
    (by decide : 0<3)

include O in
theorem small_box (x : S) (j : Nat) :
    ∃ U, Box C x U ∧ ∀ {a A b B : Nat}, 0<A → 0<B → a≤A → b≤B →
      U (point G a A) → U (point G b B) → CloseFraction j a A b B := by
  cases j with
  | zero => exact ⟨_,.whole,fun _ _ _ _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | succ j =>
    let d := 3*j+2
    have len : d.succ = 3*(j+1) := (Nat.mul_succ 3 j).symm
    obtain ⟨l,h,U,hl,hh,width,box,inside⟩ := CalibratedContinuity.meshBracket C O d x
    refine ⟨U,box,?_⟩
    intro a A b B pa pb ha hb atA atB
    obtain ⟨asL,asH⟩ := inside _ atA
    obtain ⟨btL,btH⟩ := inside _ atB
    have lowA := (marked_le C (Nat.zero_lt_succ d) pa hl ha).mp asL
    have lowB := (marked_le C (Nat.zero_lt_succ d) pb hl hb).mp btL
    have hiA := (marked_le C pa (Nat.zero_lt_succ d) ha hh).mp asH
    have hiB := (marked_le C pb (Nat.zero_lt_succ d) hb hh).mp btH
    rw [len] at lowA lowB hiA hiB
    exact ⟨ticks lowB hiA width,Nat.mul_comm B A ▸ ticks lowA hiB width⟩

include O in
theorem compare {x : S} {a b A B : Nat → Nat} (pa : ∀ k,0<A k) (pb : ∀ k,0<B k)
    (ha : ∀ k,a k≤A k) (hb : ∀ k,b k≤B k)
    (ra : Approaches C x (fun k => point G (a k) (A k)))
    (rb : Approaches C x (fun k => point G (b k) (B k))) (j : Nat) :
    ∃ T, ∀ s t, T≤s → T≤t → CloseFraction j (a s) (A s) (b t) (B t) := by
  obtain ⟨U,box,near⟩ := small_box C O x j
  obtain ⟨m,atM⟩ := ra U box
  obtain ⟨n,atN⟩ := rb U box
  exact ⟨m+n,fun s t hs ht => near (pa s) (pb t) (ha s) (hb t)
    (atM s (Nat.le_trans (Nat.le_add_right _ _) hs)) (atN t (Nat.le_trans (Nat.le_add_left _ _) ht))⟩

theorem floor_box {x : S} (live : C.lt G.bottom x) :
    ∃ d U, Box C x U ∧ ∀ {a A : Nat}, 0<A → a≤A → U (point G a A) → A ≤ d*a := by
  obtain ⟨d,i,valid,lo,hi⟩ := C.between live
  have pos : 0<i := by
    cases i with
    | zero => rw [G.first] at lo; exact (C.incompatible lo (C.refl _)).elim
    | succ j => exact Nat.zero_lt_succ j
  refine ⟨d+1,_,.low _ hi,?_⟩
  intro a A pa ha bound
  rw [Nat.mul_comm (d+1) a]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos)
    ((marked_le C (Nat.zero_lt_succ d) pa valid ha).mp (C.weak bound))

theorem charged {x : S} {a A : Nat → Nat} (pa : ∀ k,0<A k) (ha : ∀ k,a k≤A k)
    (read : Approaches C x (fun k => point G (a k) (A k))) (live : C.lt G.bottom x) :
    ∃ d T, ∀ k, T≤k → A k ≤ a k*d := by
  obtain ⟨d,U,box,inside⟩ := floor_box C live
  obtain ⟨T,bound⟩ := read _ box
  exact ⟨d,T,fun k hk => Nat.mul_comm d (a k) ▸ inside (pa k) (ha k) (bound k hk)⟩

end Edition.SourceApproximation
#print axioms Edition.SourceApproximation.unique
#print axioms Edition.SourceApproximation.compare
#print axioms Edition.SourceApproximation.charged
