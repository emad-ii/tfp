import Edition.MeasuredMenu
import Edition.StrictProduct
set_option genInjectivity false
namespace Edition.OneDetermination
open Probability OperationalProduct
open OperationalJoin (Box OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition Mark)
open FilterReal (Fraction)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {op : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join op) (P : PresentedJoin.Presentation C)
variable (F : WeakObservations.Sections C O op) (D : WeakObservations.JointReadings R (topology C O))
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (cell : X → E)
variable (cover : Partition B cell A.atoms B.top) (c : K) (z : Mark R c)
variable (prior : ∀ i, History R c (cell i)) (refined : ∀ i, History R (R.after c z.val z.property) (cell i))
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))

/-- A local observation budget is attached only to scalar results compatible
with evaluations of the original Boolean histories. Normalized candidate
histograms supply all quantities appearing in the final integer digit test. -/
def certified (p : Fraction) : Prop :=
  ∃ r : Fraction, p.lt r ∧ ∃ (U V : X → S → Prop) (j : Nat),
    (∀ i, i∈A.atoms → ∀ x, Evaluates C R (refined i) x → Box C x (U i)) ∧
    (∀ i, i∈A.atoms → ∀ x, Evaluates C R (prior i) x → Box C x (V i)) ∧
    ∀ a : HistogramFilter.Sample A.atoms, j≤a.digit →
      (∀ i, i∈A.atoms → U i (SourceApproximation.point G (a.q i) (Optimization.sumMass A.atoms a.q))) →
      (∀ i, i∈A.atoms → V i (SourceApproximation.point G (a.p i) (Optimization.sumMass A.atoms a.p))) →
      r.lt (MeasuredEntropy.digit A a)

include F D in
/-- A single measurement starts at the event/refinement syntax and ends at a
strict bit threshold of the real entropy. Both directions retain the same
initial context, reached context, finite partition, and measured leaves. -/
theorem entropy_readout (p : Fraction) :
    certified C R A cell c z prior refined p ↔
      (MeasuredEntropy.value C O R P.toLocalLaws A cell cover c z act live).lower (.nonnegative p) := by
  apply Iff.trans _ (MeasuredEntropy.lower_iff C O R P.toLocalLaws A cell cover c z act live p).symm
  constructor
  · rintro ⟨r,gap,U,V,j,u,v,test⟩
    refine ⟨r,gap,⟨⟨U,fun i hi => u i hi _ ((WeakObservations.original_history C O R P F D _ _).mpr rfl)⟩,
      ⟨V,fun i hi => v i hi _ ((WeakObservations.original_history C O R P F D _ _).mpr rfl)⟩,j⟩,?_⟩
    exact fun a h => test a h.2.2 h.1 h.2.1
  · rintro ⟨r,gap,W,test⟩
    refine ⟨r,gap,W.first.test,W.second.test,W.precision,?_,?_,fun a h u v => test a ⟨u,v,h⟩⟩
    · intro i mem x val
      exact ((WeakObservations.original_history C O R P F D _ _).mp val).symm ▸ W.first.neighborhood i mem
    · intro i mem x val
      exact ((WeakObservations.original_history C O R P F D _ _).mp val).symm ▸ W.second.neighborhood i mem

include O P F D in
theorem strict_factors {x y z} (positive : C.lt G.bottom z) (xy : C.lt x y) :
    C.lt (op z x) (op z y) ∧ C.lt (op x z) (op y z) :=
  StrictProduct.strict_factors C O op (fun {_a b d _e} ad be => C.trans (F.leftMono b ad) (F.rightMono d be))
    (WeakObservations.table (PresentedJoin.hullOrder C P) (PresentedJoin.hullLaws C O P) (PresentedJoin.liftedReader C P R)
      (PresentedJoin.hullPartial C O P) (WeakObservations.hullSections C O P F) (WeakObservations.hullJoint C O P R D))
    positive xy

variable (menu : List (MeasuredMenu.Candidate C R A cell c))
variable (histories : ∀ (z : MeasuredMenu.Candidate C R A cell c) i,
  History R (R.after c z.val.val z.val.property) (cell i))

include F D in
/-- The full finite-menu revision report on these reached real laws. An update
survives exactly when every certified lower threshold on its histories is also
certified on the corresponding histories of every listed competitor. -/
theorem real_revision_iff (u : MeasuredMenu.Candidate C R A cell c) :
    MeasuredMenu.IsMin (MeasuredMenu.actual C O R P.toLocalLaws A cell cover c live) menu u ↔
      u∈menu ∧ ∀ k, k∈menu → ∀ p, certified C R A cell c u.val prior (histories u) p →
        certified C R A cell c k.val prior (histories k) p := by
  have bridge (k : MeasuredMenu.Candidate C R A cell c) (p : Fraction) :
      certified C R A cell c k.val prior (histories k) p ↔ MeasuredMenu.Margin C R A cell c k p :=
    (entropy_readout C O R P F D A cell cover c k.val prior (histories k) k.property live p).trans
      (MeasuredEntropy.lower_iff C O R P.toLocalLaws A cell cover c k.val k.property live p)
  apply (MeasuredMenu.optimizer_iff C O R P.toLocalLaws A cell cover c live u menu).trans
  exact ⟨fun h => ⟨h.1,fun k hk p hu => (bridge k p).mpr (h.2 k hk p ((bridge u p).mp hu))⟩,
    fun h => ⟨h.1,fun k hk p hu => (bridge k p).mp (h.2 k hk p ((bridge u p).mpr hu))⟩⟩

end Edition.OneDetermination
#print axioms Edition.OneDetermination.entropy_readout
#print axioms Edition.OneDetermination.strict_factors
#print axioms Edition.OneDetermination.real_revision_iff
