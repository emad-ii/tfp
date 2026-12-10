import Edition.RealBranchWeight
import Edition.RealAccountingCapstone

set_option genInjectivity false
namespace Edition.RealAccountingJoin
open Edition.Probability (Grid Neighborhoods DenseMarks Separated OrderedAddition Additive Continuous)
open Edition.FiniteRealChain
open Edition.RealFlag (Complement FiniteOrder)
open Edition.RealBranchWeight (weightRawChain)
open Edition.Cauchy (Scalar)

universe u
variable {K : Type} {S : Type u} (A : MassAlgebra K)

structure Calibration where
  G : Grid S
  O : OrderedAddition K
  N : Neighborhoods S
  M : Neighborhoods K
  dense : DenseMarks G N
  sep : Edition.RealBranchWeight.StrictSep O M
  read : S → K
  readAdd : Additive G O read
  unitRead : read G.top = A.one
  sameAdd : ∀ x y, A.add x y = O.add x y
  cScalar : ∀ d, Continuous N M (fun x => A.mul d (read x))
  cover : ∀ {X : Type} (xs : List X) {q : X → K}, Valid A xs q →
        ∀ i, ∃ x, read x = q i

structure RawAccounting (Q : Calibration (S := S) A) where
  cost : {X : Type} → (X → K) → (X → K) → K
  share : K → K → K
  shareAdd : ∀ d, Additive Q.G Q.O (fun x => share (Q.read x) d)
  whole : ∀ d, share A.one d = d
  cShare : ∀ d, Continuous Q.N Q.M (fun x => share (Q.read x) d)
  raw : ∀ {X Y : Type} (xs : List X) (ys : List Y) {q p : X → K}
      {r s : X → Y → K}, Valid A xs q → Valid A xs p → Dom A q p →
      (∀ i, Valid A ys (r i)) → (∀ i, Valid A ys (s i)) →
      (∀ i, A.pos (q i) → Dom A (r i) (s i)) →
      cost (joint A q r) (joint A p s) =
        A.add (cost q p) (sum A xs (fun i => share (q i) (cost (r i) (s i))))
  congr : ∀ {X : Type} {q p q' p' : X → K},
    (∀ i, q i = q' i) → (∀ i, p i = p' i) → cost q p = cost q' p'
  self : ∀ {X : Type} (xs : List X) {p : X → K}, Valid A xs p → cost p p = A.zero
  swap : ∀ {X Y : Type} (xs : List X) (ys : List Y) {r s : X × Y → K},
    Valid A (cart xs ys) r → Valid A (cart xs ys) s → Dom A r s →
    cost r s = cost (fun z : Y × X => r (z.2,z.1)) (fun z : Y × X => s (z.2,z.1))

def weighted (Q : Calibration (S := S) A) (L : RawAccounting A Q) : Accounting A where
  cost := L.cost
  congr := fun h₁ h₂ => L.congr h₁ h₂
  self := fun {_} xs {_} hp => L.self xs hp
  swap := fun {_ _} xs ys {_ _} hr hs h => L.swap xs ys hr hs h
  chain := fun {_ _} xs ys {_ _ _ _} vq vp access vr vs supported =>
    weightRawChain A Q.G Q.O Q.N Q.M Q.dense Q.sep Q.read Q.readAdd Q.unitRead
      Q.sameAdd L.share L.shareAdd L.whole L.cShare Q.cScalar
      (fun {_} xs {_} vq => Q.cover xs vq) (@L.cost) (@L.raw) xs ys vq vp access vr vs supported

#print axioms weighted
end Edition.RealAccountingJoin
