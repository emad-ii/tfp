import ThermalFamily

namespace OneExchange

private theorem add_shuffle (w x y z : Nat) :
    (w + x) + (y + z) = (w + y) + (x + z) := by
  rw [Nat.add_assoc w x, ← Nat.add_assoc x y, Nat.add_comm x y, Nat.add_assoc y x,
    ← Nat.add_assoc w y]

private theorem add_mul (a b c : Nat) : (a + b) * c = a*c + b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add _ _ _).trans
    ((congrArg (fun x => x + c*b) (Nat.mul_comm c a)).trans (congrArg (fun x => a*c + x) (Nat.mul_comm c b))))

private theorem add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => exact (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | succ a ih =>
    exact ih (Nat.succ.inj ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

private theorem add_right_cancel {a b c : Nat} (h : b + a = c + a) : b = c :=
  add_left_cancel ((Nat.add_comm a b).trans (h.trans (Nat.add_comm c a)))

abbrev Joint := Bool × Bool → Nat

def exchange (q : Joint) (keep swap : Nat) : Joint :=
  fun ij => keep * q ij + swap * q (ij.2, ij.1)

def upperA (q : Joint) := q (true, false) + q (true, true)
def upperB (q : Joint) := q (false, true) + q (true, true)

theorem upperA_exchange (q : Joint) (a b : Nat) :
    upperA (exchange q a b) = a * upperA q + b * upperB q := by
  change (_ + _) + (_ + _) = a * (_ + _) + b * (_ + _)
  rw [Nat.mul_add, Nat.mul_add, add_shuffle]

theorem upperB_exchange (q : Joint) (a b : Nat) :
    upperB (exchange q a b) = a * upperB q + b * upperA q := by
  change (_ + _) + (_ + _) = a * (_ + _) + b * (_ + _)
  rw [Nat.mul_add, Nat.mul_add, add_shuffle]

def countJoint (q : Joint) :=
  (q (false, false) + q (false, true)) + (q (true, false) + q (true, true))

private theorem count_joint_mix (q p : Joint) (a b : Nat) :
    countJoint (fun ij => a * q ij + b * p ij) = a * countJoint q + b * countJoint p := by
  unfold countJoint
  rw [Nat.mul_add a, Nat.mul_add b, Nat.mul_add a, Nat.mul_add a, Nat.mul_add b, Nat.mul_add b]
  rw [add_shuffle (a*q (false, false)), add_shuffle (a*q (true, false)),
    add_shuffle (a*q (false, false) + a*q (false, true))]

theorem exchange_count (q : Joint) (a b : Nat) :
    countJoint (exchange q a b) = (a + b) * countJoint q := by
  change countJoint (fun ij => a * q ij + b * q (ij.2, ij.1)) = _
  rw [count_joint_mix, add_mul]
  have h : countJoint (fun ij => q (ij.2, ij.1)) = countJoint q :=
    add_shuffle _ _ _ _
  rw [h]

theorem swap_preserves_energy_grade (i j : Bool) :
    i.toNat + j.toNat = j.toNat + i.toNat :=
  Nat.add_comm _ _

theorem opposite_mean_balances (q : Joint) (a b : Nat) :
    upperA (exchange q a b) + upperB (exchange q a b) =
      (a + b) * (upperA q + upperB q) := by
  rw [upperA_exchange, upperB_exchange]
  rw [add_mul, Nat.mul_add, Nat.mul_add]
  rw [add_shuffle]
  rw [Nat.add_comm (b * upperB q) (b * upperA q)]

theorem positive_flow_iff (q : Joint) (a b : Nat) (active : 0 < b) :
    (a + b) * upperA q < upperA (exchange q a b) ↔ upperA q < upperB q :=
  ⟨fun h =>
    let scaled : a * upperA q + b * upperA q < a * upperA q + b * upperB q :=
      (add_mul a b (upperA q)) ▸ ((upperA_exchange q a b) ▸ h)
    Nat.lt_of_not_ge fun ge =>
      Nat.not_lt_of_le (Nat.mul_le_mul_left b ge) (Nat.lt_of_add_lt_add_left scaled),
   fun h =>
    let scaled := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h active) (a * upperA q)
    (add_mul a b (upperA q)).symm ▸ ((upperA_exchange q a b).symm ▸ scaled)⟩

theorem no_flow_iff (q : Joint) (a b : Nat) (active : 0 < b) :
    upperA (exchange q a b) = (a + b) * upperA q ↔ upperA q = upperB q :=
  ⟨fun h =>
    let scaled := (upperA_exchange q a b).symm.trans (h.trans (add_mul a b (upperA q)))
    (Nat.eq_of_mul_eq_mul_left active (add_left_cancel scaled)).symm,
   fun h => (upperA_exchange q a b).trans
    ((congrArg (fun x => a * upperA q + b * x) h.symm).trans (add_mul a b (upperA q)).symm)⟩

def thermalPair (ag ae bg be : Nat) : Joint := fun ij =>
  (if ij.1 then ae else ag) * (if ij.2 then be else bg)

theorem zero_heat_iff_same_odds (ag ae bg be a b : Nat) (active : 0 < b) :
    upperA (exchange (thermalPair ag ae bg be) a b) =
      (a + b) * upperA (thermalPair ag ae bg be)
    ↔ ae * bg = be * ag :=
  (no_flow_iff _ _ _ active).trans
    ⟨fun h =>
      (add_right_cancel (show ae * bg + ae * be = ag * be + ae * be from h)).trans (Nat.mul_comm ag be),
     fun h => show ae * bg + ae * be = ag * be + ae * be from
       congrArg (· + ae * be) (h.trans (Nat.mul_comm be ag))⟩

theorem warm_contact_preserves_positive (q g a b : Nat)
    (bath : 0 < g) (active : 0 < b) : 0 < a * q + b * g :=
  Nat.lt_of_lt_of_le (Nat.mul_pos active bath) (Nat.le_add_left ..)

def runWarmContacts (q : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => q
  | (a, b, g) :: rest => runWarmContacts (a*q + b*g) rest

theorem finite_warm_contacts_preserve_positive (q : Nat) (schedule : List (Nat × Nat × Nat))
    (start : 0 < q) (warm : ∀ x, x ∈ schedule → 0 < x.2.1 ∧ 0 < x.2.2) :
    0 < runWarmContacts q schedule := by
  induction schedule generalizing q with
  | nil => exact start
  | cons x tail ih =>
    obtain ⟨a,b,g⟩ := x
    have head := warm (a,b,g) (.head _)
    exact ih _ (warm_contact_preserves_positive q g a b head.2 head.1)
      (fun x h => warm x (.tail _ h))

#print axioms exchange_count
#print axioms finite_warm_contacts_preserve_positive

#print axioms upperA_exchange
#print axioms upperB_exchange
#print axioms swap_preserves_energy_grade
#print axioms opposite_mean_balances
#print axioms positive_flow_iff
#print axioms no_flow_iff
#print axioms zero_heat_iff_same_odds
#print axioms warm_contact_preserves_positive

open Edition.Optimization Edition.RationalChain

def marks : List Bool := [false, true]

def coin (a b : Nat) : Bool → Nat
  | false => a
  | true => b

def alternatives (q g : Bool → Nat) : Bool → Bool → Nat
  | false => q
  | true => g

def bathMix (q g : Bool → Nat) (a b : Nat) (level : Bool) : Nat :=
  a * q level + b * g level

private theorem all_rows (q g : Bool → Nat) (mass : sumMass marks q = sumMass marks g) :
    RowTotal marks marks (alternatives q g) (sumMass marks g) :=
  fun c _ => match c with | false => mass | true => rfl

private theorem fixed_rows (g : Bool → Nat) :
    RowTotal marks marks (fun _ => g) (sumMass marks g) :=
  fun _ _ => rfl

private theorem ratio_ext {x y : Ratio} (n : x.numerator = y.numerator)
    (d : x.denominator = y.denominator) : x = y := by cases x; cases y; cases n; cases d; rfl

private theorem cancel_inf (x y : Ratio) (m : Nat) (pos : 0 < m)
    (h : x.below (y.inflate m)) : x.below y := by
  change x.numerator * (m * y.denominator) ≤ (m * y.numerator) * x.denominator at h
  rw [← Edition.Arithmetic.mul_assoc, Nat.mul_comm x.numerator m,
    Edition.Arithmetic.mul_assoc, Edition.Arithmetic.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h pos

/-- Rational specialization of the branch-labelled KL bound. The observation
total increases from N to (a+b)N; the kept branch contributes only aN. -/
theorem bath_mix_contraction (q g : Bool → Nat) (a b : Nat)
    (mass : sumMass marks q = sumMass marks g) (ng : 0 < sumMass marks g)
    (full : ∀ i, 0 < g i) (active : 0 < a + b) :
    (cost marks (bathMix q g a b) (bathMix g g a b)).below ((cost marks q g).power a) := by
  let c := coin a b
  let r := alternatives q g
  let s : Bool → Bool → Nat := fun _ => g
  let v := (cost marks q g).power a
  let common := ((cost marks c c).denominator ^ (sumMass marks g)) *
    ((cost marks g g).denominator ^ b * 1)
  have cf : 0 < (cost marks c c).denominator :=
    (cost_finite_iff _ _ _ (show 0 < sumMass marks c by
      change 0 < a + (b + 0)
      exact (congrArg (a + ·) (Nat.add_zero b)).symm ▸ active)).mpr (fun _ _ h => h)
  have gf : 0 < (cost marks g g).denominator :=
    (cost_finite_iff _ _ _ ng).mpr (fun i _ _ => full i)
  have commonPos : 0 < common := Nat.mul_pos (Nat.pow_pos cf)
    (Nat.mul_pos (Nat.pow_pos gf) Nat.zero_lt_one)
  have erase := table_data_processing marks marks (transpose (joint c r))
    (transpose (joint c s)) (by decide)
  change (cost marks (bathMix q g a b) (bathMix g g a b)).below
    (cost (grid marks marks) (transpose (joint c r)) (transpose (joint c s))) at erase
  rw [← transpose_cost, chain marks marks c c r s _ _ (all_rows q g mass) (fixed_rows g)] at erase
  have factor : (((cost marks c c).power (sumMass marks g)).times (rowFactor marks marks c r s)) =
      v.inflate common := by
    apply ratio_ext
    · change (cost marks c c).denominator ^ (sumMass marks g) *
        ((cost marks q g).numerator ^ a * ((cost marks g g).denominator ^ b * 1)) =
        common * (cost marks q g).numerator ^ a
      exact (congrArg (fun x => _ * x)
        (Nat.mul_comm ((cost marks q g).numerator ^ a) _)).trans (Edition.Arithmetic.mul_assoc _ _ _).symm
    · change (cost marks c c).denominator ^ (sumMass marks g) *
        ((cost marks q g).denominator ^ a * ((cost marks g g).denominator ^ b * 1)) =
        common * (cost marks q g).denominator ^ a
      exact (congrArg (fun x => _ * x)
        (Nat.mul_comm ((cost marks q g).denominator ^ a) _)).trans (Edition.Arithmetic.mul_assoc _ _ _).symm
  rw [factor] at erase
  exact cancel_inf _ _ _ commonPos erase

#print axioms bath_mix_contraction

end OneExchange
