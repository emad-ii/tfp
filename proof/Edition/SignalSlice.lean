import Edition.ProjectedPosterior

set_option genInjectivity false

namespace Edition.SignalSlice
open Optimization RealKLExtension HardEvidenceProjection
open FiniteBayes (Law Kernel push posterior)
open ProjectedPosterior (signal)
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq Y]

abbrev grid (p : Law X Nat) (k : Kernel X Y Nat) := RationalChain.grid p.support k.support
abbrev joint (p : Law X Nat) (k : Kernel X Y Nat) := RationalChain.joint p.mass k.weight

private theorem totals {T : Type u} (xs : List T) (f : T → Nat) :
    sumMass xs f = FiniteBayes.total xs f := by
  induction xs with
  | nil => rfl
  | cons a t ih => exact congrArg (f a + ·) ih

omit [DecidableEq Y] in
/-- The denominator of the observed signal is measured on the original joint table. -/
theorem joint_scale (p : Law X Nat) (k : Kernel X Y Nat) :
    sumMass (grid p k) (joint p k) = (push p k).scale := by
  have row (i : X) : sumMass k.support (k.weight i) = k.scale :=
    (totals _ _).trans (k.normalized i)
  exact (RationalChain.joint_total _ _ _ _ _ (fun i _ => row i)).trans
    (congrArg (· * k.scale) ((totals _ _).trans p.normalized))

private theorem sum_event_cross {T : Type u} (L : List T) (E : T → Bool) (a b : T → Nat)
    (A B : Nat) (h : ∀ i, i∈L → B*a i = A*b i) :
    B * eventMass L E a = A * eventMass L E b := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change B*((if E i then a i else 0)+eventMass xs E a) =
      A*((if E i then b i else 0)+eventMass xs E b)
    rw [Nat.mul_add,Nat.mul_add,ih (fun j hj => h j (.tail _ hj))]
    cases e : E i with
    | true => exact congrArg (· + _) (h i (.head _))
    | false => rfl

theorem signal_fraction (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) :
    (push p k).scale * eventMass (grid p k) (signal b) s =
      sumMass (grid p k) s * (push p k).mass b := by
  have h := sum_event_cross (grid p k) (signal b) s (joint p k) _ _ same.2.2
  rw [joint_scale,ProjectedPosterior.event_marginal] at h
  exact h

private theorem signal_positive (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (pos : 0 < (push p k).mass b) :
    0 < eventMass (grid p k) (signal b) s := by
  have g := signal_fraction p k b s same
  cases e : eventMass (grid p k) (signal b) s with
  | succ n => exact Nat.zero_lt_succ _
  | zero =>
    rw [e,Nat.mul_zero] at g
    exact False.elim ((Nat.ne_of_gt (Nat.mul_pos same.1 pos)) g.symm)

/-- Strict rational probes of the measured event surprise, in bits. -/
def surpriseCut (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (m n : Nat) : Prop :=
  (push p k).mass b ^ n * 2 ^ m < (push p k).scale ^ n

private theorem event_probe (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (pos : 0 < (push p k).mass b) (m n : Nat) :
    LogOrder.lowerCut (eventValue (grid p k) (signal b) s (signal_positive p k b s same pos)) m n ↔
      surpriseCut p k b m n := by
  let L := grid p k
  let E : X × Y → Bool := signal b
  have frac := signal_fraction p k b s same
  have bound : (push p k).mass b ≤ (push p k).scale := by
    rw [← ProjectedPosterior.event_marginal,← joint_scale]
    exact event_le_total _ _ _
  let x : PointScore.Mass := ⟨eventMass L E s,sumMass L s,signal_positive p k b s same pos,event_le_total _ _ _⟩
  let y : PointScore.Mass := ⟨(push p k).mass b,(push p k).scale,pos,bound⟩
  have eq : x.den*y.num=y.den*x.num := frac.symm
  have bit := LogOrder.bracket_cut_iff x 1 Nat.zero_lt_one m n
  rw [Nat.mul_one] at bit
  exact bit.trans ⟨LogOrder.cut_mono x y (Nat.le_of_eq eq) m n,
                   LogOrder.cut_mono y x (Nat.le_of_eq eq.symm) m n⟩

/-- Pointwise normalized equalities retain every count presentation tied at the minimum. -/
def posteriorCells (p : Law X Nat) (k : Kernel X Y Nat) (b : Y)
    (pos : 0 < (push p k).mass b) (q : X × Y → Nat) : Prop :=
  0 < sumMass (grid p k) q ∧ ∀ ij, ij ∈ grid p k →
      (posterior p k b pos).scale * q ij = sumMass (grid p k) q *
        (if signal b ij then (posterior p k b pos).mass ij.1 else 0)

theorem optimizer_iff (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s q : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (pos : 0 < (push p k).mass b) :
    NormalizedOpt (grid p k) s (Face (grid p k) (signal b)) q ↔ posteriorCells p k b pos q :=
  (normalized_opt_same_reference _ _ _ _ _ same).trans
    (ProjectedPosterior.optimizer_iff_posterior p k b pos q)

theorem signal_lower (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s q : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (pos : 0 < (push p k).mass b)
    (face : Face (grid p k) (signal b) q) (fin : (cost (grid p k) q s).finite) (m n : Nat) :
    surpriseCut p k b m n →
      LogOrder.lowerCut (RationalKL.finiteValue (grid p k) q s face.1 same.1 fin) m n :=
  fun cut => (event_lower _ _ _ _ face same.1 (signal_positive p k b s same pos) fin)
    m n ((event_probe p k b s same pos m n).mpr cut)

/-- The very same evaluated cost and signal determine both the entire optimizer
fiber and its exact attained bit value. The report requires a finite returned
value, and its probes are exactly those of the original pushed signal. -/
theorem minimum_report_iff (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s q : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (pos : 0 < (push p k).mass b) :
    (∃ face : Face (grid p k) (signal b) q, ∃ value : RationalKL.BitValue,
      RationalKL.evaluate (grid p k) q s face.1 same.1 = some value ∧
      ∀ m n, LogOrder.lowerCut value m n ↔ surpriseCut p k b m n) ↔
      posteriorCells p k b pos q := by
  let L := grid p k
  let E : X × Y → Bool := signal b
  have epos := signal_positive p k b s same pos
  have opt := optimizer_iff p k b s q same pos
  constructor
  · rintro ⟨face,value,ev,probes⟩
    have supported := (RationalKL.finite_iff_support L q s face.1 same.1).mp ⟨value,ev⟩
    have fin := (cost_finite_iff L q s face.1).mpr supported
    have returned : RationalKL.evaluate L q s face.1 same.1 =
        some (RationalKL.finiteValue L q s face.1 same.1 fin) := dite_eq_left fin
    have v := Option.some.inj (ev.symm.trans returned)
    have sameQ := (hits_minimum_iff L E q s face same.1 epos fin).mp
      (fun m n hit => (event_probe p k b s same pos m n).mpr ((probes m n).mp (v.symm ▸ hit)))
    exact opt.mp ((HardEvidenceProjection.optimizer_iff L E s q epos).mpr sameQ)
  · intro cells
    have full := opt.mpr cells
    have face := full.1
    have fin := full.2.1
    have sameQ := (HardEvidenceProjection.optimizer_iff L E s q epos).mp full
    have back := (hits_minimum_iff L E q s face same.1 epos fin).mpr sameQ
    exact ⟨face,RationalKL.finiteValue L q s face.1 same.1 fin,dite_eq_left fin,
      fun m n => ⟨fun hit => (event_probe p k b s same pos m n).mp (back m n hit),
                  signal_lower p k b s q same pos face fin m n⟩⟩

/-- The canonical attaining counts come directly from the observed joint table. -/
theorem attained (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (pos : 0 < (push p k).mass b) :
    let q := restrict (signal b) (joint p k)
    NormalizedOpt (grid p k) s (Face (grid p k) (signal b)) q := by
  apply (normalized_opt_same_reference _ _ _ _ _ same).mpr
  exact conditioned_attains _ _ _ ((ProjectedPosterior.event_marginal p k b).symm ▸ pos)

/-- A prior-null signal sends the actual evaluator to its infinite branch at
every feasible histogram. An empty face is allowed and has no optimizer. -/
theorem null_report (p : Law X Nat) (k : Kernel X Y Nat) (b : Y) (s : X × Y → Nat)
    (same : sameLaw (grid p k) s (joint p k)) (null : (push p k).mass b = 0) :
    (∀ q (face : Face (grid p k) (signal b) q),
      RationalKL.evaluate (grid p k) q s face.1 same.1 = none) ∧
    ¬ ∃ q, NormalizedOpt (grid p k) s (Face (grid p k) (signal b)) q := by
  let L := grid p k
  let E : X × Y → Bool := signal b
  have frac := signal_fraction p k b s same
  rw [null,Nat.mul_zero] at frac
  have no : ¬ 0 < eventMass L E s := fun h =>
    Nat.ne_of_gt (Nat.mul_pos (push p k).positive h) frac
  constructor
  · intro q face
    exact (RationalKL.infinite_iff_support_failure L q s face.1 same.1).mpr (fun sup =>
      no ((finite_feasible_iff L E s).mp ⟨q,face,(cost_finite_iff L q s face.1).mpr sup⟩))
  · intro h
    exact no ((attainment_iff L E s).mp h)

/-- Changing the joint reference to any proportional count table on the same
listed grid preserves every candidate's finite/infinite branch and all its
finite KL probes. No candidate optimality or feasibility is required. -/
theorem presentation_cost {T : Type u} (L : List T) (s j q : T → Nat) (same : sameLaw L s j)
    (hq : 0<sumMass L q) :
    ((cost L q s).finite ↔ (cost L q j).finite) ∧
    ∀ (f : (cost L q s).finite) (g : (cost L q j).finite) m n,
      LogOrder.lowerCut (RationalKL.finiteValue L q s hq same.1 f) m n ↔
      LogOrder.lowerCut (RationalKL.finiteValue L q j hq same.2.1 g) m n := by
  let U := sumMass L j ^ sumMass L q
  let V := sumMass L s ^ sumMass L q
  let S := cost L q s
  let J := cost L q j
  have common := cost_reference_congr L q _ _ same.2.2
  have scaleS := reference_rescale_coordinates L q s (sumMass L j)
  have scaleJ := reference_rescale_coordinates L q j (sumMass L s)
  have num : U*S.numerator=V*J.numerator :=
    scaleS.1.symm.trans ((congrArg Optimization.Ratio.numerator common).trans scaleJ.1)
  have den : U*S.denominator=V*J.denominator :=
    scaleS.2.symm.trans ((congrArg Optimization.Ratio.denominator common).trans scaleJ.2)
  have posU : 0 < U := Nat.pow_pos same.2.1
  have posV : 0 < V := Nat.pow_pos same.1
  have factor {a b : Nat} (h : 0<a*b) : 0<b := by
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ n => exact Nat.zero_lt_succ _
  have exchange (a b c : Nat) : (a*b)*c=(a*c)*b := by
    rw [Arithmetic.mul_assoc,Nat.mul_comm b c,← Arithmetic.mul_assoc]
  have equal : U*(S.numerator*J.denominator)=U*(J.numerator*S.denominator) := by
    rw [←Arithmetic.mul_assoc,num,exchange V J.numerator J.denominator,← den,
      exchange U S.denominator J.numerator,Arithmetic.mul_assoc]
  have equality : S.numerator*J.denominator=J.numerator*S.denominator :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq equal) posU)
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq equal.symm) posU)
  constructor
  · exact ⟨fun h => factor (den ▸ Nat.mul_pos posU h),
           fun h => factor (den.symm ▸ Nat.mul_pos posV h)⟩
  · intro f g m n
    let x := RationalKL.reciprocal L q s hq same.1 f
    let y := RationalKL.reciprocal L q j hq same.2.1 g
    have eq : x.den*y.num=y.den*x.num := equality
    exact (LogOrder.bracket_cut_iff x _ hq m n).trans
      ((Iff.intro (LogOrder.cut_mono x y (Nat.le_of_eq eq) _ _)
         (LogOrder.cut_mono y x (Nat.le_of_eq eq.symm) _ _)).trans
          (LogOrder.bracket_cut_iff y _ hq m n).symm)

#print axioms totals
#print axioms sum_event_cross
#print axioms signal_positive
#print axioms event_probe
end Edition.SignalSlice
#print axioms Edition.SignalSlice.grid
#print axioms Edition.SignalSlice.joint
#print axioms Edition.SignalSlice.joint_scale
#print axioms Edition.SignalSlice.signal_fraction
#print axioms Edition.SignalSlice.surpriseCut
#print axioms Edition.SignalSlice.posteriorCells
#print axioms Edition.SignalSlice.optimizer_iff
#print axioms Edition.SignalSlice.signal_lower
#print axioms Edition.SignalSlice.minimum_report_iff
#print axioms Edition.SignalSlice.attained
#print axioms Edition.SignalSlice.null_report
#print axioms Edition.SignalSlice.presentation_cost
