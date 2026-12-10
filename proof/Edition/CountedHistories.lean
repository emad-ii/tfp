import Edition.WeakMeasuredScale
set_option genInjectivity false

namespace Edition.CountedHistories
open Probability
open OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Mark Partition)
open PresentedJoin
universe u v w

/-- Bounded division in the observed context. Normalized multiplication
guarantees the one admissible integer. No inverse or chooser is supplied. -/
def exactQuotient (den target : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if (n+1)*den = target then n+1 else exactQuotient den target n

theorem exactQuotient_spec {k den t : Nat} (positive : 0 < den) (equation : k*den = t)
    (n : Nat) (bound : k ≤ n) : exactQuotient den t n = k := by
  induction n with
  | zero => exact (Nat.eq_zero_of_le_zero bound).symm
  | succ n ih =>
    unfold exactQuotient
    split
    next hit => exact Nat.eq_of_mul_eq_mul_right positive (hit.trans equation.symm)
    next miss =>
      have ne : k ≠ n+1 := fun h => miss (h ▸ equation)
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne bound ne))

private theorem cancelSub (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => exact congrArg (fun n : Nat => n-0) (Nat.zero_add b)
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

variable {S : Type u} {G : Grid S} {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K := K) B G.bottom G.top G.join f) (rows : MarkedAccounting.Rows R)

/-- On a rationally recorded experiment the evaluator uses integer arithmetic
at every internal node. The primitive reader is queried only at atomic leaves.
The positive refinement carries the original dependent context. -/
def run : {c : K} → {a : E} → History R c a → Nat
  | c, a, .atom _ _ => rows.index c (R.read c a)
  | c, _, .certain _ => rows.depth c+1
  | _, _, .either _ a b => run a + run b
  | c, _, .negative a => rows.depth c+1 - run a
  | _, _, .union a b m => run a + run b - run m
  | c, _, @History.followed _ _ _ _ _ _ _ _ a _ h t u =>
      exactQuotient (rows.depth (R.after c a h)+1) (run t * run u) (rows.depth c+1)
  | _, _, .null _ _ _ => 0

variable (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)
variable (F : WeakObservations.Sections C O f) (D : WeakObservations.JointReadings R (topology C O))

include P F D in
theorem run_read {c : K} {a : E} (t : History R c a) :
    run R rows t = rows.index c (R.read c a) := by
  let s := countedScale C O P R rows F D
  have added (k : K) (a b : E) (dis : B.disjoint a b) :
      rows.index k (R.read k (B.union a b)) = rows.index k (R.read k a) + rows.index k (R.read k b) :=
    s.add k a b (R.disjointRead k a b dis)
  induction t with
  | atom => rfl
  | certain c =>
    change rows.depth c+1 = rows.index c (R.read c B.top)
    rw [R.topRead,MarkedAccounting.atTop R C rows]
  | @either c a b dis t u it iu =>
    exact ((congrArg (fun n => n + run R rows u) it).trans (congrArg (fun n => rows.index c (R.read c a) + n) iu)).trans (added c a b dis).symm
  | @negative c a t it =>
    have h := added c a _ (B.disjointComplement a)
    rw [B.unionComplement,R.topRead,MarkedAccounting.atTop R C rows] at h
    change rows.depth c+1 - run R rows t = _
    rw [it,h,cancelSub]
  | @union c a b t u m it iu im =>
    obtain ⟨v,d,ev,a',ev'⟩ := B.decomposeUnion a b
    have h := added c _ v d
    have h' := added c a v a'
    rw [ev] at h
    rw [ev'] at h'
    change run R rows t + run R rows u - run R rows m = _
    rw [it,iu,im,h,h',← Nat.add_assoc,Nat.add_comm (rows.index c (R.read c a)) (rows.index c (R.read c (B.meet a b))),
      Nat.add_assoc,cancelSub]
  | @followed c a b h t u it iu =>
    have eq := s.mul c a h b
    change rows.index c (f (R.read c a) (R.read (R.after c a h) b)) * rows.index (R.after c a h) G.top =
      rows.index c (R.read c a) * rows.index (R.after c a h) (R.read (R.after c a h) b) at eq
    rw [← R.meetRead,MarkedAccounting.atTop R C rows] at eq
    change exactQuotient _ (run R rows t * run R rows u) _ = _
    rw [it,iu]
    exact exactQuotient_spec (Nat.zero_lt_succ _) eq _
      (rows.represents c _ (Or.inr ⟨B.meet a b,rfl⟩)).1
  | @null c a b h t it =>
    change 0 = rows.index c (R.read c (B.meet a b))
    have e := nullReading (hullOrder C P) (hullLaws C O P) (hullPartial C O P) (liftedReader C P R) c a b h
    change R.read c (B.meet a b) = G.bottom at e
    rw [e,MarkedAccounting.atNull R C rows]

end Edition.CountedHistories
#print axioms Edition.CountedHistories.exactQuotient_spec
#print axioms Edition.CountedHistories.run_read
