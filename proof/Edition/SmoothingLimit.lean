import Edition.MixedKL
import Edition.MixedSmoothing
import Edition.SmoothingChannel
import Edition.GridLower

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.SmoothingLimit
open Optimization RealKLExtension InteriorKL MixedFace
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

/-- A strict lower rational bound on the actual Cauchy name, witnessed by
an eventually satisfied rational bound strictly above the tested threshold. -/
def Lower (v : RealName) (m n : Nat) : Prop :=
  ∃ a b : Nat, 0<b ∧ m*b < a*n ∧ ∃ T, ∀ k, T≤k → a*v.den k ≤ b*v.num k

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem al (a b c : Nat) : a+(b+c)=b+(a+c) := by rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]
private theorem rd (a b c : Nat) : (a+b)*c=a*c+b*c := by rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem strengthened {m n a b D v : Nat} (lo : m*b < a*n) (meas : a*D ≤ b*v) :
    (m*b+1)*D ≤ (n*b)*v := calc
  _ ≤ (a*n)*D := Nat.mul_le_mul_right D lo
  _ = n*(a*D) := by rw [Nat.mul_comm a n,mul_assoc]
  _ ≤ n*(b*v) := Nat.mul_le_mul_left n meas
  _ = _ := (mul_assoc n b v).symm

/-- A strict lower cut of the recovered real supplies the extra log-reading
ticks for one smoothing comparison and one three-tick interior comparison. -/
theorem visible [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U) (nd : U.Nodup)
    (z : Face U V) (m n : Nat) (hit : Lower (MixedKL.value apart nd z) m n) :
    ∃ K, 0<K ∧ ∃ T, ∀ k, T≤k → LogOrder.lowerCut (actual z k) ((m*K+3*n)+1) (n*K) := by
  obtain ⟨a,b,bp,sep,A,H⟩ := hit
  let c := 3*n+3
  let K := c*b
  have cp : 0<c := Nat.lt_of_lt_of_le (by decide : 0<3) (Nat.le_add_left _ _)
  refine ⟨K,Nat.mul_pos cp bp,A+n*K,fun k hk => ?_⟩
  let D := upperDen (actual z k) k
  let d := upperNum (actual z k) k
  have digits : (m*b+1)*D ≤ (n*b)*d := strengthened sep (H k (Nat.le_trans (Nat.le_add_right A _) hk))
  have exp : (m*K+c)*D ≤ (n*K)*d := calc
    _ = c*((m*b+1)*D) := by
      dsimp only [K]
      conv => lhs; simp only [rd,Nat.mul_add,Nat.mul_one,Nat.one_mul,mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [rd,Nat.mul_add,Nat.mul_one,Nat.one_mul,mul_assoc,lc,Nat.mul_comm]
    _ ≤ c*((n*b)*d) := Nat.mul_le_mul_left c digits
    _ = _ := by
      dsimp only [K]
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
  have fine : n*K < D := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left (n*K) A) hk) Nat.lt_two_pow_self)
      (Nat.le_mul_of_pos_left _ (z.q.positive k))
  refine ⟨k,?_⟩
  change (((m*K+3*n)+1)*(actual z k).divisor)*2^k+n*K < (n*K)*d
  rw [mul_assoc]
  change ((m*K+3*n)+1)*D+n*K < _
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left fine _) _
  have e : ((m*K+3*n)+1)*D+D ≤ (m*K+c)*D := by
    rw [←Nat.succ_mul]
    apply Nat.mul_le_mul_right
    change (m*K+3*n+1)+1 ≤ m*K+(3*n+3)
    rw [Nat.add_assoc (m*K) (3*n),Nat.add_assoc (m*K)]
    exact Nat.add_le_add_left (Nat.le_succ _) _
  exact Nat.le_trans e exp

private theorem length_pos (L : List X) (q : X → Nat) (hq : 0 < sumMass L q) : 0<L.length := by
  cases L with
  | nil => exact False.elim (Nat.lt_irrefl _ hq)
  | cons _ _ => exact Nat.zero_lt_succ _

private theorem splitMember (U V : List X) (i : X) (h : i∈U++V) : i∈U ∨ i∈V := by
  induction U with
  | nil => exact .inr h
  | cons x xs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ hm =>
      rcases ih hm with a|b
      · exact .inl (.tail _ a)
      · exact .inr b

private theorem floor_live {U V : List X} (z : Face U V) (s : Nat) :
    ∀ i ∈ U++V, 0<z.q.counts s i → sumMass (U++V) (z.p.counts s) ≤ z.F*z.p.counts s i := by
  intro i hi live
  rcases splitMember U V i hi with h|h
  · exact z.pfloor s i h
  · exact False.elim (Nat.ne_of_gt live (z.zero s i h))

private theorem smooth_floor (L : List X) (u : Nat) (q : X → Nat) :
    Floors L ((u+1)*L.length) (SmoothingChannel.smooth L u q) := by
  intro i _
  rw [SmoothingChannel.smoothTotal]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private theorem smooth_near [DecidableEq X] (L : List X) (nd : L.Nodup) (u H : Nat) (q r : X → Nat)
    (qr : CloseLaw L H q r) : Near L H (SmoothingChannel.smooth L u q) (SmoothingChannel.smooth L u r) := by
  intro i hi
  rw [SmoothingChannel.smoothTotal,SmoothingChannel.smoothTotal]
  have b := FaceNames.affine_close (a:=u*L.length) (b:=(u+1)*L.length) (c:=1)
    ((Nat.succ_mul u L.length).symm ▸ Nat.le_add_right (u*L.length) L.length) (coordinate_close L q r H i nd hi qr)
  rw [Nat.one_mul,Nat.one_mul] at b
  exact b

private theorem smooth_pos (L : List X) (u : Nat) (q : X → Nat) (hq : 0<sumMass L q) :
    0<sumMass L (SmoothingChannel.smooth L u q) :=
  (SmoothingChannel.smoothTotal L u q).symm ▸ Nat.mul_pos
    (Nat.mul_pos (Nat.zero_lt_succ _) (length_pos L q hq)) hq

private theorem smooth_finite (L : List X) (u : Nat) (q p : X → Nat) (hq : 0<sumMass L q) (hp : 0<sumMass L p) :
    (cost L (SmoothingChannel.smooth L u q) (SmoothingChannel.smooth L u p)).finite :=
  (cost_finite_iff _ _ _ (smooth_pos L u q hq)).mpr fun _ _ _ => Nat.lt_of_lt_of_le hp (Nat.le_add_left _ _)

/-- Actual shared smoothing preserves every strict lower bound with a positive 
margin for a subsequent interior comparison. -/
theorem smoothed_witness [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U) (distinct : U.Nodup)
    (z : Face U V) (m n : Nat) (hit : Lower (MixedKL.value apart distinct z) m n) :
    ∃ K u, 0<K ∧ ∃ T, ∀ k, T≤k →
      ∃ hx hy hf, LogOrder.lowerCut (RationalKL.finiteValue (U++V)
        (SmoothingChannel.smooth (U++V) u (z.q.counts k))
        (SmoothingChannel.smooth (U++V) u (z.p.counts k)) hx hy hf) (m*K+3*n) (n*K) := by
  obtain ⟨K,kp,T,hit'⟩ := visible apart distinct z m n hit
  let a := m*K+3*n
  let b := n*K
  let j := MixedSmoothing.cutoff z.F a b
  refine ⟨K,MixedSmoothing.weight z.F j,kp,T,fun s hs => ?_⟩
  have f := (cost_finite_iff _ _ _ (z.q.positive s)).mpr (supported z s)
  exact GridLower.cut_transfer (U++V) (z.q.counts s) (z.p.counts s) z.F j a b
    (z.q.positive s) (z.p.positive s) f z.fpos (floor_live z s)
    (MixedSmoothing.enough z.F a b z.fpos) (hit' s hs)

/-- Every representing sequence eventually clears each strict finite rational 
lower threshold of the recovered face real. An unsupported rational evaluation
is represented by none and clears every finite threshold. -/
theorem liminf [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U)
    (ud : U.Nodup) (ld : (U++V).Nodup) (z : Face U V) (m n : Nat)
    (hit : Lower (MixedKL.value apart ud z) m n) (Q P : Nat → X → Nat)
    (hQ : ∀ k, 0<sumMass (U++V) (Q k)) (hP : ∀ k, 0<sumMass (U++V) (P k))
    (cq : Represents (U++V) z.q Q) (cp : Represents (U++V) z.p P) :
    ∃ T, ∀ k, T≤k →
      RationalKL.evaluate (U++V) (Q k) (P k) (hQ k) (hP k) = none ∨
      ∃ v, RationalKL.evaluate (U++V) (Q k) (P k) (hQ k) (hP k) = some v ∧ LogOrder.lowerCut v m n := by
  let L := U++V
  obtain ⟨K,u,kp,T,t⟩ := smoothed_witness apart ud z m n hit
  let F := (u+1)*L.length
  let H := mesh K F L.length
  obtain ⟨A,a⟩ := cq H
  obtain ⟨B,b⟩ := cp H
  refine ⟨T+(A+B),fun k hk => ?_⟩
  obtain ⟨sx,sy,sf,cut⟩ := t k (Nat.le_trans (Nat.le_add_right T _) hk)
  have both := Nat.le_trans (Nat.le_add_left (A+B) T) hk
  have cn := a k (Nat.le_trans (Nat.le_add_right A B) both)
  have pn := b k (Nat.le_trans (Nat.le_add_left B A) both)
  let S := SmoothingChannel.smooth L u
  have ls := length_pos L (Q k) (hQ k)
  have qn := smooth_pos L u (Q k) (hQ k)
  have pr := smooth_pos L u (P k) (hP k)
  have fin := smooth_finite L u (Q k) (P k) (hQ k) (hP k)
  have transport := interior_modulus L (S (z.q.counts k)) (S (z.p.counts k)) (S (Q k)) (S (P k))
    sx sy qn pr sf fin K F kp (Nat.mul_pos (Nat.zero_lt_succ _) ls)
    (smooth_floor L u _) (smooth_floor L u _) (smooth_floor L u _)
    (smooth_near L ld u H _ _ cn) (smooth_near L ld u H _ _ pn)
  exact SmoothingChannel.extended_raw L ld ls u (Q k) (P k) (hQ k) (hP k) qn pr fin m n (transport m n cut)

end Edition.SmoothingLimit
#print axioms Edition.SmoothingLimit.visible
#print axioms Edition.SmoothingLimit.smoothed_witness
#print axioms Edition.SmoothingLimit.liminf
