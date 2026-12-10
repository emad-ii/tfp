import Edition.OriginalHistory
import Edition.MarkedAccounting
set_option genInjectivity false
namespace Edition.PresentedJoin
open Probability
open OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Mark Partition)
universe u v w

variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (F : Sections C O f) (D : JointReadings R (topology C O))
variable (rows : MarkedAccounting.Rows R)
def liftedRows : MarkedAccounting.Rows (liftedReader C P R) :=
  ⟨rows.depth,rows.index,rows.represents⟩

variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (cell : X → E)
variable (cover : Partition B cell A.atoms B.top) (right : ∀ z i, B.below (B.meet z (cell i)) (cell i))

/-- The cost is calculated from the independent cell marks at the initial and
reached contexts. The hull has judgmentally identical readings and endpoints. -/
def observedBits (c : K) (z : Mark R c) : RationalKL.BitValue :=
  MarkedAccounting.entropyValue (liftedReader C P R) (hullOrder C P) (hullLaws C O P)
    (hullPartial C O P) (liftedRows C P R rows) (liftedSections C O P F)
    (liftedDensity C O P R D) A cell cover right c z

/-- Every reported refinement yields an optimizer and every optimizer on the
image of that menu factors through an original reported refinement. -/
theorem observed_optimum (c : K) (menu : List (Mark R c)) (q : X → Nat) :
    (∃ z, z ∈ menu ∧ MarkedAccounting.counts R rows cell (R.after c z.val z.property) = q ∧
      ∀ y, y ∈ menu → ∀ m n,
        LogOrder.lowerCut (observedBits C O P R F D rows A cell cover right c z) m n →
        LogOrder.lowerCut (observedBits C O P R F D rows A cell cover right c y) m n) ↔
      Optimization.NormalizedOpt A.atoms (MarkedAccounting.counts R rows cell c)
        (MarkedAccounting.seen R rows cell c menu) q :=
  MarkedAccounting.marked_bits_report (liftedReader C P R) (hullOrder C P) (hullLaws C O P)
    (hullPartial C O P) (liftedRows C P R rows) (liftedSections C O P F)
    (liftedDensity C O P R D) A cell cover right c menu q

end Edition.PresentedJoin
#print axioms Edition.PresentedJoin.observedBits
#print axioms Edition.PresentedJoin.observed_optimum
