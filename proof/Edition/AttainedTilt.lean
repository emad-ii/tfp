import Edition.BoundaryMaxEnt

set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.AttainedTilt
open Optimization BoundaryMaxEnt
open Arithmetic (mul_assoc)
universe u
variable {X : Type u}

def tilt (K : X → Nat) (M b : Nat) (i : X) := b^(M-K i)

private theorem pc (x a b : Nat) : (x^a)^b=x^(a*b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.pow_succ,ih,Nat.mul_succ,power_add]

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]
private theorem ac (a b c : Nat) : a+(b+c)=b+(a+c) := by
  rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]

private theorem subAdd {a b : Nat} (h : b≤a) : (a-b)+b=a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a => rw [Nat.succ_sub_succ_eq_sub]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem complement_sum (L : List X) (K q : X → Nat) (M : Nat)
    (bounded : ∀ i, i∈L → K i≤M) :
    weightedSum L q (fun i => M-K i)+weightedSum L q K = M*sumMass L q := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change (q i*(M-K i)+weightedSum xs q _)+(q i*K i+weightedSum xs q K) = M*(q i+sumMass xs q)
    have h := ih (fun j hj => bounded j (.tail _ hj))
    rw [Nat.mul_add,Nat.mul_comm M (q i),←h]
    calc
      _ = (q i*(M-K i)+q i*K i) + (weightedSum xs q (fun j => M-K j) + weightedSum xs q K) := by
        conv => lhs; simp only [Nat.add_assoc,ac,Nat.add_comm]
        all_goals conv => rhs; simp only [Nat.add_assoc,ac,Nat.add_comm]
      _ = _ := by rw [← Nat.mul_add,subAdd (bounded i (.head _))]

private theorem face_weight (L : List X) (K q : X → Nat) (M b : Nat) (bp : 0<b)
    (bounded : ∀ i, i∈L → K i≤M)
    (feasible : Budget L K (weightedSum L (tilt K M b) K) (sumMass L (tilt K M b)) q) :
    let r := tilt K M b
    (weightProduct L r r)^(sumMass L q) ≤ (weightProduct L q r)^(sumMass L r) := by
  let r := tilt K M b
  let n := sumMass L q
  let t := sumMass L r
  let level := fun i => M-K i
  have cross : t*weightedSum L q K ≤ n*weightedSum L r K := (Nat.mul_comm (weightedSum L r K) n) ▸ feasible.2
  have total : n*(weightedSum L r level + weightedSum L r K) =
      t*(weightedSum L q level + weightedSum L q K) := by
    rw [complement_sum L K r M bounded,complement_sum L K q M bounded]
    change n*(M*t)=t*(M*n)
    conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
    all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
  rw [Nat.mul_add,Nat.mul_add] at total
  have le : n*weightedSum L r level ≤ t*weightedSum L q level := by
    apply Nat.le_of_not_lt
    intro bad
    exact Nat.lt_irrefl _ (total ▸ Nat.add_lt_add_of_lt_of_le bad cross)
  change (weightProduct L r r)^n ≤ (weightProduct L q r)^t
  rw [weighted_power_network L r r level b (fun _ _ _ => rfl),
    weighted_power_network L q r level b (fun _ _ _ => rfl),pc,pc,
    Nat.mul_comm (weightedSum L r level),Nat.mul_comm (weightedSum L q level)]
  exact Nat.pow_le_pow_right bp le

private theorem compare (L : List X) (K q : X → Nat) (M b : Nat) (bp : 0<b)
    (bounded : ∀ i, i∈L → K i≤M) (rt : 0<sumMass L (tilt K M b))
    (feasible : Budget L K (weightedSum L (tilt K M b) K) (sumMass L (tilt K M b)) q) :
    let r := tilt K M b
    perMassBelow L q r (shannon L q) (shannon L r) ∧
      (perMassBelow L r q (shannon L r) (shannon L q) → sameLaw L q r) := by
  let r := tilt K M b
  let N := sumMass L q
  let T := sumMass L r
  let A := N^N
  let B := weightProduct L q q
  let V := weightProduct L q r
  let W := weightProduct L r r
  let U := T^N
  have w : W^N ≤ V^T := face_weight L K q M b bp bounded feasible
  have gi : V*A ≤ B*U := RationalGibbs.cost_nonneg L q r feasible.1 rt
  have norm : (T^T)^N=U^T := by change (T^T)^N=(T^N)^T; rw [pc,pc,Nat.mul_comm T N]
  have lower : A^T*W^N ≤ (V*A)^T := by
    rw [product_power,Nat.mul_comm (V^T)]
    exact Nat.mul_le_mul_left _ w
  constructor
  · change A^T*W^N ≤ (T^T)^N*B^T
    rw [norm,Nat.mul_comm (U^T),←product_power]
    exact Nat.le_trans lower (Nat.pow_le_pow_left gi T)
  · intro rev
    change (T^T)^N*B^T ≤ A^T*W^N at rev
    rw [norm,Nat.mul_comm (U^T),←product_power] at rev
    have powers := Nat.le_trans rev lower
    have reverseBound : B*U ≤ V*A := by
      cases ht : T with
      | zero => exact False.elim (Nat.lt_irrefl 0 (ht ▸ rt))
      | succ n =>
        apply Nat.le_of_not_lt
        intro wrong
        have strict : (V*A)^(n+1)<(B*U)^(n+1) :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt wrong) n))
            (Nat.mul_lt_mul_of_pos_left wrong (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) wrong)))
        exact Nat.not_lt_of_ge (ht ▸ powers) strict
    have eq := (RationalGibbs.cost_eq_one_iff L q r feasible.1 rt).mp (Nat.le_antisymm gi reverseBound)
    exact ⟨feasible.1,rt,fun i hi => (Nat.mul_comm _ _).trans ((eq i hi).trans (Nat.mul_comm _ _))⟩

/-- Positive attainment and characterization for an integer exponential tilt
whose computed expectation is the supplied budget. All rivals use their
own count totals. The bound is an inequality on expectation. -/
theorem tilt_report (L : List X) (K : X → Nat) (M b : Nat) (bp : 0<b)
    (bounded : ∀ i, i∈L → K i≤M) (rt : 0<sumMass L (tilt K M b)) :
    let r := tilt K M b
    let C := Budget L K (weightedSum L r K) (sumMass L r)
    NormalizedMax L C r ∧ ∀ q, NormalizedMax L C q ↔ C q ∧ sameLaw L q r := by
  let r := tilt K M b
  let C := Budget L K (weightedSum L r K) (sumMass L r)
  have feasible : C r := ⟨rt,Nat.le_of_eq (Nat.mul_comm _ _)⟩
  have best : NormalizedMax L C r := ⟨feasible,fun q hq => (compare L K q M b bp bounded rt hq).1⟩
  refine ⟨best,fun q => ?_⟩
  constructor
  · intro opt
    exact ⟨opt.1,(compare L K q M b bp bounded rt opt.1).2 (opt.2 r feasible)⟩
  · rintro ⟨hq,same⟩
    have len : 0<L.length := by
      cases L with
      | nil => exact False.elim (Nat.lt_irrefl 0 rt)
      | cons => exact Nat.zero_lt_succ _
    have pos : ∀ s, C s → 0<sumMass L s := fun _ h => h.1
    exact (normalized_counting_opt_iff L C q pos len).mp
      ((normalized_opt_same_law L (fun _ => 1) q r C same ⟨fun _ => feasible,fun _ => hq⟩).mpr
        ((normalized_counting_opt_iff L C r pos len).mpr best))


/-- Recognition for a supplied rational cap c/d. The multiplier is tested
against the input moment by an integer equality. -/
theorem attained_at_budget (L : List X) (K : X → Nat) (M b c d : Nat)
    (bp : 0<b) (dp : 0<d) (bounded : ∀ i, i∈L → K i≤M)
    (rt : 0<sumMass L (tilt K M b))
    (calibration : c*sumMass L (tilt K M b) = d*weightedSum L (tilt K M b) K) :
    let r := tilt K M b
    NormalizedMax L (Budget L K c d) r ∧
      ∀ q, NormalizedMax L (Budget L K c d) q ↔ Budget L K c d q ∧ sameLaw L q r := by
  let r := tilt K M b
  let T := sumMass L r
  let V := weightedSum L r K
  have eq (q : X → Nat) : Budget L K c d q ↔ Budget L K V T q := by
    have perm (x y t : Nat) : x*(y*t)=y*(x*t) := lc x y t
    have swap : T*c=d*V := (Nat.mul_comm _ _).trans calibration
    have test : T*(d*weightedSum L q K) ≤ T*(c*sumMass L q) ↔
        d*(T*weightedSum L q K) ≤ d*(V*sumMass L q) := by
      rw [perm T d,←mul_assoc T c,swap,mul_assoc]
    exact ⟨fun h => ⟨h.1,Nat.le_of_mul_le_mul_left (test.mp (Nat.mul_le_mul_left T h.2)) dp⟩,
      fun h => ⟨h.1,Nat.le_of_mul_le_mul_left (test.mpr (Nat.mul_le_mul_left d h.2)) rt⟩⟩
  have toMax (q : X → Nat) : NormalizedMax L (Budget L K c d) q ↔ NormalizedMax L (Budget L K V T) q :=
    ⟨fun h => ⟨(eq q).mp h.1,fun z hz => h.2 z ((eq z).mpr hz)⟩,
     fun h => ⟨(eq q).mpr h.1,fun z hz => h.2 z ((eq z).mp hz)⟩⟩
  have report := tilt_report L K M b bp bounded rt
  exact ⟨(toMax r).mpr report.1,fun q => (toMax q).trans ((report.2 q).trans
    ⟨fun h => ⟨(eq q).mpr h.1,h.2⟩,fun h => ⟨(eq q).mp h.1,h.2⟩⟩)⟩

/-- On three marked atoms with complexities 0,1,2 the entered cap 4/7
lies strictly between the minimum 0 and the counting mean 1. -/
theorem three_atom :
    let L : List Nat := [0,1,2]
    let K := fun i : Nat => i
    let r := tilt K 2 2
    NormalizedMax L (Budget L K 4 7) r ∧
      ∀ q, NormalizedMax L (Budget L K 4 7) q ↔ Budget L K 4 7 q ∧ sameLaw L q r := by
  apply attained_at_budget [0,1,2] (fun i : Nat => i) 2 2 4 7 (by decide) (by decide) _ (by decide) (by decide)
  intro i hi
  cases hi with
  | head => decide
  | tail _ h =>
    cases h with
    | head => decide
    | tail _ k =>
      cases k with
      | head => decide
      | tail _ t => exact nomatch t

end Edition.AttainedTilt

#print axioms Edition.AttainedTilt.tilt
#print axioms Edition.AttainedTilt.tilt_report
#print axioms Edition.AttainedTilt.attained_at_budget
#print axioms Edition.AttainedTilt.three_atom
