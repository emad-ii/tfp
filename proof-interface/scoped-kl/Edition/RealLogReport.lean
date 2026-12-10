import Edition.RealAccountingJoin

set_option genInjectivity false
namespace Edition.RealLogReport
open Edition.FiniteRealChain
open Edition.RealFlag
open Edition.RealPointCost
open Edition.RealAccountingCapstone (Alignment Faithful tightCases)
open Edition.Cauchy (Scalar)
open Edition.RealAccountingJoin (Calibration RawAccounting weighted)

universe u
variable {K : Type} {S : Type u} (A : MassAlgebra K) (R : Scalar K) (C : Complement A)

/-- Logarithm is defined on positive arguments only. No real logarithm
value at zero, decision of equality, or case-selector is needed. -/
structure LogData where
  weakTest : ∀ {x y}, R.le x y ↔ ¬ R.lt y x
  shift : ∀ {x y}, R.lt x y → ∃ d, Pos R d ∧ R.add d x = y
  decay : K → K
  nlog : (x : K) → Pos R x → K
  decayPos : ∀ {t}, Pos R t → Pos R (decay t)
  decayBelowOne : ∀ {t}, Pos R t → R.lt (decay t) R.one
  expAddition : ∀ {x y}, Pos R x → Pos R y →
        decay (R.add x y) = R.mul (decay x) (decay y)
  nlogPos : ∀ {x} (hx : Pos R x), R.lt x R.one → Pos R (nlog x hx)
  inverse : ∀ {x} (hx : Pos R x), R.lt x R.one → decay (nlog x hx) = x
  zero_eq : A.zero = R.zero
  one_eq : A.one = R.one
  nonneg_iff : ∀ x, A.nonneg x ↔ R.le R.zero x
  nlogOne : ∀ h : Pos R A.one, nlog A.one h = A.zero

def calibrationScale (E : LogData A R) (D : Accounting A) : K :=
  atomScore A D C (E.decay R.one)

theorem pointLogInterior (M : Alignment A R C) (E : LogData A R) (D : Accounting A)
    (faithful : Faithful A D) :
    A.pos (calibrationScale A R C E D) ∧
    ∀ {x} (h : Pos R x), R.lt x R.one →
      atomScore A D C x = A.mul (calibrationScale A R C E D) (E.nlog x h) := by
  let s := atomScore A D C
  have product {x y} (xp : Pos R x) (xu : R.lt x R.one)
      (yp : Pos R y) (yu : R.lt y R.one) : s (R.mul x y) = R.add (s x) (s y) := by
    rw [← M.mul_eq, ← M.add_eq]
    exact realPointProduct A D C ((M.pos_iff x).mpr xp) ((M.pos_iff y).mpr yp)
      (M.complementPos xu) (M.complementPos yu)
  have positive {x} (xp : Pos R x) (xu : R.lt x R.one) : Pos R (s x) := by
    apply (M.pos_iff _).mp
    exact faithful (boolAtoms A).list (point_valid A (boolAtoms A) true)
      (binary_valid A (C.posNonneg ((M.pos_iff x).mpr xp))
        (C.posNonneg (M.complementPos xu)) (C.norm x))
      (point_dom A _ ((M.pos_iff x).mpr xp)) ⟨false, fun e => by
        change A.zero = C.comp x at e
        exact A.not_pos_zero (e.symm ▸ M.complementPos xu)⟩
  have main := determinesPositiveLog R E.weakTest E.shift E.decay s
    E.decayPos E.decayBelowOne E.expAddition (fun h₁ h₂ h₃ h₄ => product h₁ h₂ h₃ h₄)
    (fun h₁ h₂ => positive h₁ h₂)
  refine ⟨(M.pos_iff _).mpr main.1, ?_⟩
  intro x xp xu
  have atLog := main.2 (E.nlogPos xp xu)
  rw [E.inverse xp xu, ← M.mul_eq] at atLog
  exact atLog

theorem probability_upper (M : Alignment A R C) (E : LogData A R)
    (O : FiniteOrder A) {X : Type} [DecidableEq X]
    (F : Atoms A X) (i : X) {p : X → K} (vp : Valid A F.list p) :
    ¬ R.lt R.one (p i) := by
  let d := sum A F.list (off A i p)
  have dpos : R.le R.zero d :=
    (E.nonneg_iff d).mp (sum_nonneg A O F.list _ (fun j _ => off_nonneg A i p vp.1 j))
  have b := R.add_mono (R.le_refl (p i)) dpos
  rw [← E.zero_eq, ← M.add_eq, A.add_zero, ← M.add_eq, split_total A F i vp, E.one_eq] at b
  exact fun bad => R.incompatible bad b

theorem atPoint (M : Alignment A R C) (E : LogData A R)
    (O : FiniteOrder A) (D : Accounting A) (faithful : Faithful A D)
    {X : Type} [DecidableEq X] (F : Atoms A X)
    (i : X) {p : X → K} (vp : Valid A F.list p) (positive : A.pos (p i)) :
    D.cost (point A i) p =
      A.mul (calibrationScale A R C E D) (E.nlog (p i) ((M.pos_iff _).mp positive)) := by
  apply tightCases R (P := R.lt (p i) R.one)
  · intro inner
    exact (realPointCost A F D C i vp positive (M.complementPos inner)).trans
      ((pointLogInterior A R C M E D faithful).2 ((M.pos_iff _).mp positive) inner)
  · intro notInner
    have eq : p i = A.one :=
      (R.tight notInner (probability_upper A R C M E O F i vp)).trans E.one_eq.symm
    refine (cost_certain A C O F D i vp eq).trans ?_
    have nlog_of_eq_one {x} (hx : Pos R x) (h : x = A.one) : E.nlog x hx = A.zero := by
      cases h
      exact E.nlogOne hx
    rw [nlog_of_eq_one _ eq,A.mul_zero]

def contribution {X : Type} (M : Alignment A R C) (E : LogData A R)
    (sub : K → K → K) (k : K) (q p : X → K) (access : Dom A q p) (f : X → K) : Prop :=
  ∀ i, (∀ h : A.pos (q i), f i = A.mul k (A.mul (q i)
      (sub (E.nlog (p i) ((M.pos_iff _).mp (access i h))) (E.nlog (q i) ((M.pos_iff _).mp h))))) ∧
    (¬ A.pos (q i) → f i = A.zero)

theorem pointwiseUnique {X : Type} (M : Alignment A R C) (E : LogData A R)
    (sub : K → K → K) (k : K) (q p : X → K) (access : Dom A q p) (f g : X → K)
    (hf : contribution A R C M E sub k q p access f)
    (hg : contribution A R C M E sub k q p access g) :
    ∀ i, f i = g i := by
  intro i
  apply tightCases R (P := A.pos (q i))
  · exact fun h => ((hf i).1 h).trans ((hg i).1 h).symm
  · exact fun h => ((hf i).2 h).trans ((hg i).2 h).symm

theorem supportedReport (M : Alignment A R C) (E : LogData A R)
    (O : FiniteOrder A) {X : Type} [DecidableEq X] (F : Atoms A X)
    (D : Accounting A) (faithful : Faithful A D) {q p : X → K}
    (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p)
    (cancel : ∀ {a b c}, A.add a c = A.add b c → a = b)
    (sub : K → K → K) (subAdd : ∀ a b, A.add (sub a b) b = a)
    (mulAssoc : ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z)) :
    let k := calibrationScale A R C E D
    A.pos k ∧
    ∃ f, contribution A R C M E sub k q p access f ∧ D.cost q p = sum A F.list f := by
  let k := calibrationScale A R C E D
  let f (i : X) := sub (A.mul (q i) (D.cost (point A i) p))
                       (A.mul (q i) (D.cost (point A i) q))
  have termEq (i : X) : A.add (f i) (A.mul (q i) (D.cost (point A i) q)) =
      A.mul (q i) (D.cost (point A i) p) := subAdd _ _
  have posK := (pointLogInterior A R C M E D faithful).1
  refine ⟨posK, f, ?_, cost_eq_of_atom_differences A F D vq vp access (fun h => cancel h) f termEq⟩
  intro i
  constructor
  · intro h
    apply cancel (c := A.mul (q i) (D.cost (point A i) q))
    refine (termEq i).trans ?_
    rw [atPoint A R C M E O D faithful F i vp (access i h),
        atPoint A R C M E O D faithful F i vq h]
    have swap : A.mul k (A.mul (q i)
        (sub (E.nlog (p i) ((M.pos_iff _).mp (access i h))) (E.nlog (q i) ((M.pos_iff _).mp h)))) =
      A.mul (q i) (A.mul k
        (sub (E.nlog (p i) ((M.pos_iff _).mp (access i h))) (E.nlog (q i) ((M.pos_iff _).mp h)))) := by
      rw [← mulAssoc,A.mul_comm k (q i),mulAssoc]
    rw [swap, ← A.mul_add, ← A.mul_add, subAdd]
  · intro hn
    have z : q i = A.zero := (R.tight
      (fun h => R.incompatible h ((E.nonneg_iff _).mp (vq.1 i)))
      (fun h => hn ((M.pos_iff _).mpr h))).trans E.zero_eq.symm
    have ez := termEq i
    rw [z, A.zero_mul, A.zero_mul, A.add_zero] at ez
    exact ez

theorem calibratedSupportedReport (Q : Calibration (S := S) A) (L : RawAccounting A Q)
    (M : Alignment A R C) (E : LogData A R) (O : FiniteOrder A)
    {X : Type} [DecidableEq X] (F : Atoms A X) (faithful : Faithful A (weighted A Q L))
    {q p : X → K} (vq : Valid A F.list q) (vp : Valid A F.list p) (access : Dom A q p)
    (cancel : ∀ {a b c}, A.add a c = A.add b c → a = b)
    (sub : K → K → K) (subAdd : ∀ a b, A.add (sub a b) b = a)
    (mulAssoc : ∀ x y z, A.mul (A.mul x y) z = A.mul x (A.mul y z)) :
    let k := calibrationScale A R C E (weighted A Q L)
    A.pos k ∧
    ∃ f, contribution A R C M E sub k q p access f ∧ L.cost q p = sum A F.list f :=
  supportedReport A R C M E O F (weighted A Q L) faithful vq vp access (fun h => cancel h)
    sub subAdd mulAssoc

#print axioms pointLogInterior
#print axioms atPoint
#print axioms pointwiseUnique
#print axioms supportedReport
#print axioms calibratedSupportedReport
end Edition.RealLogReport
