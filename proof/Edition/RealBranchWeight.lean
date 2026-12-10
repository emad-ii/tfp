import Edition.Cauchy
import Edition.FiniteRealChain

set_option genInjectivity false
namespace Edition.RealBranchWeight

open Edition.Probability (Grid Neighborhoods DenseMarks Separated OrderedAddition Additive Continuous calibrationUnique)
open Edition.FiniteRealChain (MassAlgebra Atoms Valid Dom Accounting joint sum sum_congr)

universe u
variable {K : Type} {S : Type u} (A : MassAlgebra K)

/-- Only positively separated score pairs require disjoint neighborhoods. -/
def StrictSep (O : OrderedAddition K) (M : Neighborhoods K) : Prop :=
  ∀ {a b}, O.lt a b → ∃ U V, M.near a U ∧ M.near b V ∧ ∀ z, U z → V z → False

private theorem calibratedOnDense (G : Grid S) (O : OrderedAddition K)
    (N : Neighborhoods S) (M : Neighborhoods K) (dense : DenseMarks G N) (sep : StrictSep O M)
    (f g : S → K) (hf : Additive G O f) (hg : Additive G O g) (unit : f G.top = g G.top)
    (cf : Continuous N M f) (cg : Continuous N M g) (x : S) : f x = g x := by
  have grid := Edition.Probability.rigidOnMarks G O f g hf hg unit
  have excl (a b : S → K) (ca : Continuous N M a) (cb : Continuous N M b)
      (same : ∀ d i, i ≤ d+1 → a (G.mark d i) = b (G.mark d i)) : ¬ O.lt (a x) (b x) := by
    intro gap
    obtain ⟨U,V,hu,hv,dis⟩ := sep gap
    obtain ⟨d,i,hi,ha,hb⟩ := dense x _ (N.inter (ca x U hu) (cb x V hv))
    exact dis _ ((same d i hi) ▸ ha) hb
  exact O.tight (excl f g cf cg grid) (excl g f cg cf (fun d i h => (grid d i h).symm))

/-- The same measured joint and the same normalized probability coordinate
from §9 determine the branch law. Continuity of a branch's contribution
in its weight is the explicit §10.1 premise; continuity of the total
transition cost D is not assumed. -/
theorem calibratedBranch
    (G : Grid S) (O : OrderedAddition K)
    (N : Neighborhoods S) (M : Neighborhoods K)
    (dense : DenseMarks G N) (sep : StrictSep O M)
    (p : S → K) (pAdd : Additive G O p) (unitRead : p G.top = A.one)
    (sameAdd : ∀ x y, A.add x y = O.add x y)
    (share : K → K → K) (d : K)
    (shareAdd : Additive G O (fun x => share (p x) d))
    (whole : share A.one d = d)
    (cShare : Continuous N M (fun x => share (p x) d))
    (cScalar : Continuous N M (fun x => A.mul d (p x)))
    (x : S) :
    share (p x) d = A.mul (p x) d := by
  have law := calibratedOnDense G O N M dense sep
    (fun x => share (p x) d) (fun x => A.mul d (p x))
    shareAdd
    (fun {a b c} h => by
      change A.mul d (p c) = O.add (A.mul d (p a)) (A.mul d (p b))
      rw [pAdd h, ← sameAdd (p a) (p b), A.mul_add, sameAdd])
    (by rw [unitRead,whole,A.mul_one]) cShare cScalar x
  exact law.trans (A.mul_comm d (p x))

/-- Transfer a joint chain using raw branch contributions to the actual
weighted chain. Coverage is used propositionally at each finite atom,
without selecting a global inverse for the probability coordinate. -/
theorem weightRawChain
    (G : Grid S) (O : OrderedAddition K)
    (N : Neighborhoods S) (M : Neighborhoods K)
    (dense : DenseMarks G N) (sep : StrictSep O M)
    (p : S → K) (pAdd : Additive G O p) (unitRead : p G.top = A.one)
    (sameAdd : ∀ x y, A.add x y = O.add x y)
    (share : K → K → K)
    (shareAdd : ∀ d, Additive G O (fun x => share (p x) d))
    (whole : ∀ d, share A.one d = d)
    (cShare : ∀ d, Continuous N M (fun x => share (p x) d))
    (cScalar : ∀ d, Continuous N M (fun x => A.mul d (p x)))
    (cover : ∀ {X : Type} (xs : List X) {q : X → K}, Valid A xs q →
        ∀ i, ∃ x, p x = q i)
    (D : {X : Type} → (X → K) → (X → K) → K)
    (raw : ∀ {X Y : Type} (xs : List X) (ys : List Y) {q r : X → K}
      {k l : X → Y → K}, Valid A xs q → Valid A xs r → Dom A q r →
      (∀ i, Valid A ys (k i)) → (∀ i, Valid A ys (l i)) →
      (∀ i, A.pos (q i) → Dom A (k i) (l i)) →
      D (joint A q k) (joint A r l) =
        A.add (D q r) (sum A xs (fun i => share (q i) (D (k i) (l i)))))
    {X Y : Type} (xs : List X) (ys : List Y) {q r : X → K}
    {k l : X → Y → K} (vq : Valid A xs q) (vr : Valid A xs r) (access : Dom A q r)
    (vk : ∀ i, Valid A ys (k i)) (vl : ∀ i, Valid A ys (l i))
    (support : ∀ i, A.pos (q i) → Dom A (k i) (l i)) :
    D (joint A q k) (joint A r l) =
      A.add (D q r) (sum A xs (fun i => A.mul (q i) (D (k i) (l i)))) := by
  refine (raw xs ys vq vr access vk vl support).trans (congrArg (A.add (D q r)) ?_)
  apply sum_congr
  intro i _
  obtain ⟨x,hx⟩ := cover xs vq i
  let d := D (k i) (l i)
  have w := calibratedBranch A G O N M dense sep p pAdd unitRead sameAdd share d
    (shareAdd d) (whole d) (cShare d) (cScalar d) x
  exact hx ▸ w

#print axioms calibratedBranch
#print axioms weightRawChain
end Edition.RealBranchWeight
