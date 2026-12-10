import Edition.MeasuredDistributivity
import Edition.NatArithmetic
set_option genInjectivity false

namespace Edition.OperationalProduct
open Probability
open OperationalJoin (OrderLaws PartialLaws)
open OperationalReadout (Events Raw)
open OperationalContinuity (dnPure)

universe u v w
variable {S : Type u} {G : Grid S}
def row (d e : Nat) := d*(e+1)+e
theorem row_den (d e : Nat) : row d e + 1 = (d+1)*(e+1) := by
  unfold row
  rw [Nat.succ_mul,Nat.add_assoc]

def RationalProducts (G : Grid S) (f : S → S → S) : Prop :=
  ∀ d i e j, i ≤ d+1 → j ≤ e+1 → f (G.mark d i) (G.mark e j) = G.mark (row d e) (i*j)

/-- Arithmetic of the lower cuts of nonnegative factors. Every comparison
is of natural numbers. The denominator index d denotes d+1. -/
def ProductUpper (a b : LocatedUnitCut) (k v : Nat) : Prop :=
  ∀ d i e j, a.mem d i → b.mem e j → (i*j)*(k+1) ≤ v*((d+1)*(e+1))

def ProductRep (a b c : LocatedUnitCut) : Prop :=
  ∀ k v, v ≤ k+1 → (upperBound c k v ↔ ProductUpper a b k v)

variable (C : MarkedOrder G) (O : OrderLaws C)
theorem lowerInNeighborhood {x : S} {U : S → Prop} (hn : (topology C O).near x U) :
    ∃ d i, (sourceCut C x).mem d i ∧ U (G.mark d i) := by
  obtain ⟨L,l,cover⟩ := hn
  obtain ⟨d,i,hi,_,ix,ok⟩ := OperationalJoin.markAboveFloor C O (windowBox C O L l)
    0 0 (Nat.zero_le _) ((G.first 0).symm ▸ C.bottom_le x)
  exact ⟨d,i,⟨hi,ix⟩,cover _ (ok _ (C.refl _) ix)⟩

/-- The pointwise supremum of lower rational products determines all
output comparisons. Only the negative form of local control is needed. -/
theorem productOfTable {f : S → S → S} (F : Sections C O f) (table : RationalProducts G f)
    (x y : S) : ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C (f x y)) := by
  intro k v hv
  refine (sourceCut_upperBound C (f x y) k v hv).trans ?_
  have bounded (d i e j : Nat) (hi : i ≤ d+1) (hj : j ≤ e+1) : i*j ≤ row d e + 1 := by
    rw [row_den]
    exact Nat.mul_le_mul hi hj
  constructor
  · intro bound d i e j hx hy
    have small : C.le (G.mark (row d e) (i*j)) (G.mark k v) := by
      rw [← table d i e j hx.1 hy.1]
      exact C.trans (F.leftMono _ hx.2) (C.trans (F.rightMono x hy.2) bound)
    exact row_den d e ▸ (C.markedOrder _ _ _ _ (bounded _ _ _ _ hx.1 hy.1) hv).mp small
  · intro major
    apply C.closedOrder
    intro violation
    apply sectionsLocal C O F (x,y) _ (rayNear (core C O) (.above (G.mark k v)) _ violation)
    rintro ⟨U,V,nu,nv,inside⟩
    obtain ⟨d,i,hx,ui⟩ := lowerInNeighborhood C O nu
    obtain ⟨e,j,hy,vj⟩ := lowerInNeighborhood C O nv
    have bad := inside _ _ ui vj
    change C.lt (G.mark k v) (f (G.mark d i) (G.mark e j)) at bad
    rw [table d i e j hx.1 hy.1] at bad
    exact C.incompatible bad ((C.markedOrder _ _ _ _ (bounded _ _ _ _ hx.1 hy.1) hv).mpr
      ((row_den d e).symm ▸ major d i e j hx hy))

/-- The converse is relative to a represented output; every output rival is
tested against exactly the same two original marked inputs. -/
theorem productOnly {f : S → S → S} (F : Sections C O f) (table : RationalProducts G f)
    (x y z : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔ z = f x y := by
  constructor
  · intro rival
    have actual := productOfTable C O F table x y
    have same := (coordinateDetermined C (f x y) (sourceCut C z)).mpr (fun k v hk =>
      ((rival k v hk).trans (actual k v hk).symm).trans (sourceCut_upperBound C _ k v hk))
    exact C.antisymm ((sourceCut_order C _ _).mp same.2) ((sourceCut_order C _ _).mp same.1)
  · rintro rfl
    exact productOfTable C O F table x y

end Edition.OperationalProduct
#print axioms Edition.OperationalProduct.productOfTable
#print axioms Edition.OperationalProduct.productOnly
