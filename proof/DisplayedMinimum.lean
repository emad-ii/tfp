import DisplayedLog
set_option genInjectivity false
namespace Edition.DisplayedKL
open Probability OperationalReadout ReadoutAccountingComposition
open OperationalJoin (OrderLaws)
open Optimization FilterReal
universe a b e
variable {S : Type a} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type b} {K : Type e} {B : Events E} {f : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (P : PresentedJoin.Presentation C)
variable (rows : MarkedAccounting.Rows R) (F : WeakObservations.Sections C O f)
variable (D : WeakObservations.JointReadings R (OperationalProduct.topology C O))
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (nd : A.atoms.Nodup)
variable (cell : X → E) (cover : Partition B cell A.atoms B.top)
variable (right : ∀ y i, B.below (B.meet y (cell i)) (cell i)) (c : K) (z : Mark R c)
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))


include nd rows F D right in
/-- On actual rational rows weak order is decidable by integer exponent
comparisons. Every nonempty finite menu has an exhibited minimum. -/
theorem attained (a : MeasuredMenu.Candidate C R A cell c)
    (tail : List (MeasuredMenu.Candidate C R A cell c)) :
    ∃ y, MeasuredMenu.IsMin (MeasuredMenu.actual C O R P.toLocalLaws A cell cover c live) (a::tail) y := by
  let score := MeasuredMenu.actual C O R P.toLocalLaws A cell cover c live
  let V := observedValue (PresentedJoin.countedScale C O P R rows F D) A cell cover right c
  let x := fun (j : MeasuredMenu.Candidate C R A cell c) =>
    computedRatio C O R P rows F D A cell cover right c j.val
  have ex (j k : MeasuredMenu.Candidate C R A cell c) :
      MeasuredMenu.LE (score j) (score k) ↔
        (x j).num^(V k.val).divisor*(x k).den^(V j.val).divisor ≤
        (x k).num^(V j.val).divisor*(x j).den^(V k.val).divisor := by
    apply (candidate_order C O R A nd cell cover c live P rows F D right j k).trans
    exact LogOrder.bit_order_iff _ _ _ _ _ _
  have total (j k : MeasuredMenu.Candidate C R A cell c) :
      MeasuredMenu.LE (score j) (score k) ∨ MeasuredMenu.LE (score k) (score j) :=
    (Nat.le_total _ _).elim (fun h => Or.inl ((ex j k).mpr h)) (fun h => Or.inr ((ex k j).mpr h))
  induction tail generalizing a with
  | nil => exact ⟨a,.head _,fun b h => by cases h with
                            | head => exact fun _ t => t
                            | tail _ h => cases h⟩
  | cons b xs ih =>
    obtain ⟨y,mem,least⟩ := ih b
    cases total a y with
    | inl wins =>
      refine ⟨a,.head _,?_⟩
      intro k hk
      cases hk with
      | head => exact fun _ p => p
      | tail _ h => exact fun p lo => least k h p (wins p lo)
    | inr wins =>
      refine ⟨y,.tail _ mem,?_⟩
      intro k hk
      cases hk with
      | head => exact wins
      | tail _ h => exact least k h

end Edition.DisplayedKL
#print axioms Edition.DisplayedKL.attained
