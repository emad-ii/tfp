import Edition.RealLogReport
import Edition.ReaderSection
import Edition.ReadoutAccountingComposition
set_option genInjectivity false

namespace Edition.RealAccountingBranch
open Probability OperationalJoin OperationalProduct FiniteRealChain
open RealAccountingJoin RealFlag RealAccountingCapstone RealLogReport
universe u v w

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {K : Type} (A : MassAlgebra K) (R : Cauchy.Scalar K)

/-- A numerical presentation of the already marked scalar. The range statement
is restricted to genuine unit masses, specified by a nonnegative complement.
No reading additivity, information cost, or logarithm is a field. -/
structure Chart where
  target : Neighborhoods K
  read : S → K
  upperUnit : read G.top = A.one
  nonneg : ∀ x, A.nonneg (read x)
  zero : A.zero = R.zero
  sameAdd : ∀ x y, A.add x y = R.add x y
  rationalMarks : ∀ d, ∃ r, ∀ i, i ≤ d+1 → read (G.mark d i) = multiple R.toOrderedAddition r i
  continuous : ∀ x U, target.near (read x) U → ∃ V, Box C x V ∧ ∀ a, V a → U (read a)
  sumCont : ∀ a b U, target.near (R.add a b) U → ∃ V W, target.near a V ∧ target.near b W ∧
    ∀ p q, V p → W q → U (R.add p q)
  separated : RealBranchWeight.StrictSep R.toOrderedAddition target
  scalarCont : ∀ d, Continuous (topology C O).toNeighborhoods target (fun x => A.mul d (read x))
  realize : ∀ x, A.nonneg x → (∃ z, A.nonneg z ∧ A.add x z = A.one) → ∃ a, read a = x

variable (V : Chart C O A R) (J : PartialLaws C) (I : FiniteOrder A)

include I in
private theorem split_sum {X : Type} (xs : List X) (q : X → K) (nn : ∀ j, A.nonneg (q j))
    (i : X) (mem : i ∈ xs) : ∃ z, A.nonneg z ∧ A.add (q i) z = sum A xs q := by
  induction mem with
  | head tail =>
    exact ⟨_,sum_nonneg A I tail q (fun j _ => nn j),rfl⟩
  | tail a _ ih =>
    obtain ⟨z,hz,eq⟩ := ih
    refine ⟨A.add (q a) z, I.addNonneg (nn _) hz, ?_⟩
    change A.add (q i) (A.add (q a) z) = A.add (q a) _
    rw [← A.add_assoc,A.add_comm (q i) (q a),A.add_assoc,eq]
    rfl

include I in
theorem all_represented {X : Type} (xs : List X) {p : X → K} (valid : Valid A xs p) (i : X) :
    ∃ s, V.read s = p i := by
  obtain ⟨z,hz,eq⟩ := split_sum A I xs p valid.nonnegative i (valid.domain.full i)
  exact V.realize _ (valid.1 i) ⟨z,hz,eq.trans valid.2⟩

include J in
theorem evaluated : Additive G R.toOrderedAddition V.read := by
  intro x y z graph
  apply evaluated_additive C O J R.toOrderedAddition V.target V.read _ _ V.rationalMarks
    V.continuous V.sumCont (fun h => V.separated h) graph
  · intro a
    change R.add a R.zero = a
    rw [← V.zero, ← V.sameAdd,A.add_zero]
  · intro a b c
    change R.add (R.add a b) c = R.add a (R.add b c)
    rw [← V.sameAdd,← V.sameAdd,← V.sameAdd,← V.sameAdd,A.add_assoc]

/-- Calibration for the actual input graph. Completeness of each finite
alphabet discharges the previously invalid off-list coverage requirement. -/
def calibration : Calibration (S := S) A where
  G := G
  O := R.toOrderedAddition
  N := (topology C O).toNeighborhoods
  M := V.target
  dense := by
    intro x U h
    obtain ⟨_,⟨d,i,hi,rfl⟩,hu⟩ := markDense C O x U h
    exact ⟨d,i,hi,hu⟩
  sep := V.separated
  read := V.read
  readAdd := evaluated C O A R V J
  unitRead := V.upperUnit
  sameAdd := V.sameAdd
  cScalar := V.scalarCont
  cover := fun {_} xs {_} vq i => all_represented C O A R V I xs vq i

variable (L : RawAccounting A (calibration C O A R V J I))
variable (P : Complement A)

theorem binary_product {x y : K} (xp : A.pos x) (yp : A.pos y)
    (xc : A.pos (P.comp x)) (yc : A.pos (P.comp y)) :
    atomScore A (weighted A (calibration C O A R V J I) L) P (A.mul x y) = A.add (atomScore A (weighted A (calibration C O A R V J I) L) P x) (atomScore A (weighted A (calibration C O A R V J I) L) P y) :=
  realPointProduct A (weighted A (calibration C O A R V J I) L) P xp yp xc yc

theorem diagonal {X : Type} [DecidableEq X] (F : Atoms A X) {q p : X → K}
    (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p) :
    A.add (L.cost q p) (sum A F.list (fun i => A.mul (q i) (L.cost (point A i) q))) =
      sum A F.list (fun i => A.mul (q i) (L.cost (point A i) p)) :=
  diagonal_balance A F (weighted A (calibration C O A R V J I) L) vq vp access

variable (M : Alignment A R P) (D : LogData A R)
variable (faith : Faithful A (weighted A (calibration C O A R V J I) L)) (sub : K → K → K)
variable (subAdd : ∀ a b, A.add (sub a b) b = a) (mulAssoc : ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z))

include faith subAdd mulAssoc in
/-- A raw score is exactly the finite contribution report on the same
supported real law. A rival total is recovered iff it has such a report. -/
theorem score_iff {X : Type} [DecidableEq X] (F : Atoms A X) {q p : X → K}
    (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p) (v : K) :
    v = L.cost q p ↔ ∃ h : X → K,
      contribution A R P M D sub (calibrationScale A R P D (weighted A (calibration C O A R V J I) L)) q p access h ∧ v = sum A F.list h := by
  have cancel {a b c : K} (eq : A.add a c = A.add b c) : a = b :=
    P.addCancel ((A.add_comm c a).trans (eq.trans (A.add_comm b c)))
  obtain ⟨_,h,hh,eq⟩ := supportedReport A R P M D I F (weighted A (calibration C O A R V J I) L) faith vq vp access (fun eq => cancel eq)
    sub subAdd mulAssoc
  constructor
  · intro val
    exact ⟨h,hh,val.trans eq⟩
  · rintro ⟨g,hg,eg⟩
    exact eg.trans ((sum_congr A F.list (fun i _ =>
      pointwiseUnique A R P M D sub _ q p access g h hg hh i)).trans eq.symm)

include M faith subAdd mulAssoc in
/-- Two raw accounting rivals with the same single binary calibration give the
same score on any two presentations of the same dominated finite laws. -/
theorem rival_scores (L' : RawAccounting A (calibration C O A R V J I))
    (faith' : Faithful A (weighted A (calibration C O A R V J I) L'))
    (sameUnit : calibrationScale A R P D (weighted A (calibration C O A R V J I) L) =
                calibrationScale A R P D (weighted A (calibration C O A R V J I) L'))
    {X : Type} [DecidableEq X] (F : Atoms A X) {q p q' p' : X → K}
    (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p)
    (sameQ : ∀ i, q i = q' i) (sameP : ∀ i, p i = p' i) : L.cost q p = L'.cost q' p' := by
  have first := (score_iff C O A R V J I L P M D faith sub subAdd mulAssoc F vq vp access _).mp rfl
  obtain ⟨h,hh,eq⟩ := first
  have second := (score_iff C O A R V J I L' P M D faith' sub subAdd mulAssoc F vq vp access _).mpr
    ⟨h,sameUnit ▸ hh,eq⟩
  exact second.trans (L'.congr sameQ sameP)

variable {E : Type v} {T : Type w} {B : OperationalReadout.Events E} {op : S → S → S}
variable (reader : OperationalReadout.Raw (K := T) B G.bottom G.top G.join op)
variable {X : Type} [DecidableEq X] (F : Atoms A X) (cells : X → E)

def readings (c : T) (i : X) : K := V.read (reader.read c (cells i))

include J in
theorem observed_valid (cover : ReadoutAccountingComposition.Partition B cells F.list B.top) (c : T) :
    Valid A F.list (readings C O A R V reader cells c) := by
  have total {xs : List X} {a} (tree : ReadoutAccountingComposition.Partition B cells xs a) :
      sum A xs (readings C O A R V reader cells c) = V.read (reader.read c a) := by
    induction tree with
    | one i => exact A.add_zero _
    | cons i _ dis ih =>
      have joined := evaluated C O A R V J (reader.disjointRead c _ _ dis)
      exact (congrArg (A.add (V.read (reader.read c (cells i)))) ih).trans
        ((V.sameAdd _ _).trans joined.symm)
  exact ⟨fun i => V.nonneg _,(total cover).trans ((congrArg V.read (reader.topRead c)).trans V.upperUnit),F.enum⟩

include faith subAdd mulAssoc in
/-- In particular, both arrays may be taken directly from two actual
contexts on a disjoint Boolean partition, with domination on these rows. -/
theorem observed_score_iff (cover : ReadoutAccountingComposition.Partition B cells F.list B.top)
    (c t : T) (access : Dom A (readings C O A R V reader cells t) (readings C O A R V reader cells c))
    (v : K) :
    let q := readings C O A R V reader cells t
    let p := readings C O A R V reader cells c
    v = L.cost q p ↔ ∃ h : X → K, contribution A R P M D sub (calibrationScale A R P D (weighted A (calibration C O A R V J I) L)) q p access h ∧
      v = sum A F.list h :=
  score_iff C O A R V J I L P M D faith sub subAdd mulAssoc F
    (observed_valid C O A R V J reader F cells cover t) (observed_valid C O A R V J reader F cells cover c)
    access v

end Edition.RealAccountingBranch
#print axioms Edition.RealAccountingBranch.calibration
#print axioms Edition.RealAccountingBranch.binary_product
#print axioms Edition.RealAccountingBranch.diagonal
#print axioms Edition.RealAccountingBranch.score_iff
#print axioms Edition.RealAccountingBranch.observed_score_iff

#print axioms Edition.RealAccountingBranch.rival_scores
