import Edition.HullOperational
set_option genInjectivity false
namespace Edition.PresentedJoin
open Probability
open OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f)

/-- Identical atoms, contexts, refinements and Boolean operations in the
completed presentation. The map changes only the proof of admissibility
at disjoint nodes. -/
def liftHistory : {c : K} → {a : E} → History R c a → History (liftedReader C P R) c a
  | _, _, .atom c a => .atom c a
  | _, _, .certain c => .certain c
  | _, _, .either dis a b => .either dis (liftHistory a) (liftHistory b)
  | _, _, .negative a => .negative (liftHistory a)
  | _, _, .union a b m => .union (liftHistory a) (liftHistory b) (liftHistory m)
  | _, _, .followed h a b => .followed h (liftHistory a) (liftHistory b)
  | _, _, .null b h a => .null b h (liftHistory a)

theorem sameEvaluation {c : K} {a : E} (q : History R c a) (s : S) :
    Evaluates C R q s ↔
    Evaluates (hullOrder C P) (liftedReader C P R) (liftHistory C P R q) s := by
  induction q generalizing s with
  | atom | certain => exact Iff.rfl
  | either _ _ _ a b | followed _ _ _ a b =>
    exact exists_congr (fun x => exists_congr (fun y =>
      and_congr (a x) (and_congr (b y) Iff.rfl)))
  | negative _ a =>
    exact exists_congr (fun x => and_congr (a x) Iff.rfl)
  | union _ _ _ a b m =>
    exact exists_congr (fun x => exists_congr (fun y => exists_congr (fun j => exists_congr (fun _ =>
      and_congr (a x) (and_congr (b y) (and_congr (m j) Iff.rfl))))))
  | null _ _ _ a => exact and_congr (a _) Iff.rfl

include P in
/-- The whole represented scalar returned by each original compound observation
is exactly determined by arithmetic of the leaves on the original context tree. -/
theorem original_history (F : Sections C O f) (D : JointReadings R (topology C O))
    {c : K} {a : E} (history : History R c a) (s : S) :
    Evaluates C R history s ↔ s = R.read c a :=
  (sameEvaluation C P R history s).trans
    (DeterminedHistory.exact (hullOrder C P) (hullLaws C O P) (hullPartial C O P)
      (liftedReader C P R) (liftedSections C O P F) (liftedDensity C O P R D) _ s)

end Edition.PresentedJoin
#print axioms Edition.PresentedJoin.sameEvaluation
#print axioms Edition.PresentedJoin.original_history
