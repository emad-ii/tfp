import Edition.SmoothingLimit
import Edition.CommonNames

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.BoundaryEnvelope
open RealKLExtension InteriorKL Optimization MixedFace SmoothingLimit
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem rd (a b c : Nat) : (a+b)*c=a*c+b*c := by rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
private theorem pc (a k n : Nat) : (a^k)^n = a^(k*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]
private theorem powStrict {x y k : Nat} (h : x<y) (hk : 0<k) : x^k<y^k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ n =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt h) n))
      (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)))

/-- A strict old-evaluator cut stays below every one of its upper digits. -/
theorem cut_under_digit (L : List X) (q p : X → Nat) (hq hp hf) (a b k : Nat)
    (hit : LogOrder.lowerCut (RationalKL.finiteValue L q p hq hp hf) a b) :
    let v := RationalKL.finiteValue L q p hq hp hf
    a*upperDen v k < b*upperNum v k := by
  let x := RationalKL.reciprocal L q p hq hp hf
  let N := sumMass L q
  let t := 2^k
  let d := LogBracket.upper x t
  have ini := (LogOrder.bracket_cut_iff x N hq a b).mp hit
  have amp : (x.num^b*2^(a*N))^t < (x.den^b)^t := powStrict ini (Nat.pow_pos (by decide))
  have upper : x.den^t ≤ x.num^t*2^d := (LogBracket.upper_spec x t).1
  change a*(N*t) < b*d
  apply Nat.lt_of_not_ge
  intro bad
  apply Nat.not_lt_of_ge _ amp
  calc
    (x.den^b)^t = (x.den^t)^b := by rw [pc,pc,Nat.mul_comm b t]
    _ ≤ (x.num^t*2^d)^b := Nat.pow_le_pow_left upper b
    _ = x.num^(b*t)*2^(b*d) := by rw [product_power,pc,pc,Nat.mul_comm t b,Nat.mul_comm d b]
    _ ≤ x.num^(b*t)*2^(a*(N*t)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bad)
    _ = _ := by rw [product_power,pc,pc,mul_assoc]

private theorem intermediate {m n a b : Nat} (sep : m*b<a*n) (bp : 0<b) :
    ∃ c d : Nat, 0<d ∧ m*d<c*n ∧ c*b<a*d := by
  have np : 0<n := by cases n with
                       | zero => exact False.elim (Nat.not_lt_zero _ ((Nat.mul_zero _) ▸ sep))
                       | succ _ => exact Nat.zero_lt_succ _
  let c := m*b+a*n
  let d := (n+n)*b
  refine ⟨c,d,Nat.mul_pos (Nat.lt_of_lt_of_le np (Nat.le_add_right n n)) bp,?_,?_⟩
  · have lt := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left sep (m*b)) np
    apply Nat.lt_of_le_of_lt _ lt
    apply Nat.le_of_eq
    dsimp [d]
    conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,lc,Nat.mul_comm]
    all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,lc,Nat.mul_comm]
  · have lt := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right sep (a*n)) bp
    apply Nat.lt_of_lt_of_eq lt
    dsimp [d]
    conv => lhs; simp only [rd,Nat.mul_add,mul_assoc,lc,Nat.mul_comm]
    all_goals conv => rhs; simp only [rd,Nat.mul_add,mul_assoc,lc,Nat.mul_comm]

def Clears (L : List X) (q p : X → Nat) (hq : 0<sumMass L q) (hp : 0<sumMass L p) (m n : Nat) : Prop :=
  RationalKL.evaluate L q p hq hp=none ∨ ∃ v, RationalKL.evaluate L q p hq hp=some v ∧ LogOrder.lowerCut v m n

/-- Rational lower cuts robust to every approximating histogram sequence,
using the original evaluator and its convention for an infinite reading. -/
def LowerEnvelope {L : List X} (q p : LawName L) (m n : Nat) : Prop :=
  ∃ a b : Nat, 0<b ∧ m*b<a*n ∧
  ∀ (Q P : Nat → X → Nat) (hQ : ∀ k, 0<sumMass L (Q k)) (hP : ∀ k, 0<sumMass L (P k)),
    Represents L q Q → Represents L p P → ∃ T, ∀ k, T≤k → Clears L (Q k) (P k) (hQ k) (hP k) a b

/-- The actual mixed-face value equals the lower envelope, on rational lower
cuts, for the original two names. Recovery supplies the converse. -/
theorem exact [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U)
    (ud : U.Nodup) (ld : (U++V).Nodup) (q p : LawName (U++V)) (z : Face U V)
    (hqz : Represents (U++V) q z.q.counts) (hpz : Represents (U++V) p z.p.counts) (m n : Nat) :
    Lower (MixedKL.value apart ud z) m n ↔ LowerEnvelope q p m n := by
  constructor
  · rintro ⟨a,b,bp,sep,T,t⟩
    obtain ⟨c,d,dp,left,right⟩ := intermediate sep bp
    refine ⟨c,d,dp,left,fun Q P hQ hP cq cp => ?_⟩
    exact liminf apart ud ld z c d ⟨a,b,bp,right,T,t⟩ Q P hQ hP
      (CommonNames.represents_from_common _ q z.q Q hqz cq)
      (CommonNames.represents_from_common _ p z.p P hpz cp)
  · rintro ⟨a,b,bp,sep,all⟩
    obtain ⟨T,t⟩ := all z.q.counts z.p.counts z.q.positive z.p.positive hqz hpz
    refine ⟨a,b,bp,sep,T,fun k hk => ?_⟩
    rcases t k hk with top|⟨v,ev,cut⟩
    · rw [stage_evaluate z k] at top
      cases top
    · have same := Option.some.inj ((stage_evaluate z k).symm.trans ev)
      cases same
      exact Nat.le_of_lt (cut_under_digit _ _ _ _ _ _ a b k cut)

private theorem initialDistinct (U V : List X) (h : (U++V).Nodup) : U.Nodup := by
  induction U with
  | nil => exact .nil
  | cons x xs ih =>
    cases h with
    | cons apart rest => exact .cons (fun j hj => apart j (List.mem_append_left V hj)) (ih rest)

/-- The witness is constructed from the two original names and the charged
candidate cells. The reference on the complement may vanish or stay positive. -/
theorem attained [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U)
    (ld : (U++V).Nodup) (x : X) (live : x∈U) (q p : LawName (U++V))
    (qpos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) q.counts)
    (ppos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) p.counts)
    (qnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass V (q.counts k)*h ≤ sumMass (U++V) (q.counts k)) :
    ∃ (z : Face U V) (v : RealName),
      Represents (U++V) q z.q.counts ∧ Represents (U++V) p z.p.counts ∧
      (∀ k, RationalKL.evaluate (U++V) (z.q.counts k) (z.p.counts k) (z.q.positive k) (z.p.positive k) =
        some (actual z k) ∧ v.num k = upperNum (actual z k) k ∧ v.den k = upperDen (actual z k) k) ∧
      (∀ m n, Lower v m n ↔ LowerEnvelope q p m n) := by
  obtain ⟨z,hq,hp,_,_⟩ := FaceRecovery.prepare apart ld x live q p qpos ppos qnull
  let ud := initialDistinct U V ld
  exact ⟨z,MixedKL.value apart ud z,hq,hp,MixedKL.exact_reading apart ud z,exact apart ud ld q p z hq hp⟩

end Edition.BoundaryEnvelope

#print axioms Edition.BoundaryEnvelope.cut_under_digit
#print axioms Edition.BoundaryEnvelope.LowerEnvelope
#print axioms Edition.BoundaryEnvelope.exact
#print axioms Edition.BoundaryEnvelope.attained
