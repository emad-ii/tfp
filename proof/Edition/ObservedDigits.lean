import Edition.MeasuredEntropy
import Edition.DeterminedInterior
set_option genInjectivity false

namespace Edition.MeasuredEntropy
open Probability
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open OperationalProduct (History)
open ReadoutAccountingComposition (Partition Mark)
open OperationalInteriorKL (Trace HistoryTrace)
open HistogramFilter (Region)
open SourceApproximation RealKLExtension Optimization
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G)
variable {X : Type} (xs : List X) {x y : X → S}

theorem eventual_inside (t : Trace C xs x) (u : Region C xs x) :
    ∃ T, ∀ k, T≤k → HistogramFilter.inside C xs u (t.counts k) :=
  EventApproximation.uniform_threshold xs _ (fun i hi => t.reads i hi _ (u.neighborhood i hi))

/-- Initial out-of-support stages may be present in an arbitrary trace.
Their displayed zero is a padding convention; all uses below are eventual. -/
def visible (a : Trace C xs x) (b : Trace C xs y) (k : Nat) : FilterReal.Fraction :=
  if ok : 0 < (cost xs (a.counts k) (b.counts k)).denominator then
    let s : HistogramFilter.Sample xs := ⟨a.counts k,b.counts k,a.total k,b.total k,ok,k⟩
    ⟨HistogramFilter.num xs s,HistogramFilter.den xs s,HistogramFilter.den_pos xs s⟩
  else ⟨0,1,Nat.zero_lt_succ _⟩

variable (O : OrderLaws C) {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (J : PresentedJoin.LocalLaws C)
variable [DecidableEq X] (A : Accounting.Alphabet X) (cell : X → E)
variable (cover : Partition B cell A.atoms B.top) (c : K) (z : Mark R c)
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))
variable (a : Trace C A.atoms (fun i => R.read (R.after c z.val z.property) (cell i)))
variable (b : Trace C A.atoms (fun i => R.read c (cell i)))

theorem cofinal_digits (W : Windows C R A cell c z) :
    ∃ T, ∀ k, T≤k → (observations C O R J A cell cover c z act live).sample W (visible C A.atoms a b k) := by
  obtain ⟨F,_,r,floor⟩ := HistogramFilter.floor_region C A.atoms _ live
  obtain ⟨M,m⟩ := eventual_inside C A.atoms a W.first
  obtain ⟨N,n⟩ := eventual_inside C A.atoms b (W.second.inter C A.atoms r)
  refine ⟨(M+N)+W.precision,?_⟩
  intro k hk
  have late := Nat.le_trans (Nat.le_add_right (M+N) _) hk
  have qin := m k (Nat.le_trans (Nat.le_add_right M N) late)
  have pin := n k (Nat.le_trans (Nat.le_add_left N M) late)
  have hf := InteriorKL.reference_floor_finite A.atoms _ _ (a.total k) (b.total k) F
    (floor _ (b.total k) (fun i hi => (pin i hi).2))
  let s : HistogramFilter.Sample A.atoms := ⟨a.counts k,b.counts k,a.total k,b.total k,hf,k⟩
  refine ⟨s,⟨qin,fun i hi => (pin i hi).1,Nat.le_trans (Nat.le_add_left _ _) hk⟩,?_⟩
  have hpos : 0 < (cost A.atoms (a.counts k) (b.counts k)).denominator := hf
  unfold visible
  rw [dite_eq_left hpos]
  rfl

def nameDigit (v : InteriorKL.RealName) (k : Nat) : FilterReal.Fraction := ⟨v.num k,v.den k,v.positive k⟩

theorem close_digits (v : InteriorKL.RealName)
    (fits : InteriorKL.IsLimit A.atoms (OperationalInteriorKL.law C O A.atoms a)
      (OperationalInteriorKL.law C O A.atoms b) v) (h : Nat) :
    ∃ T, ∀ k, T≤k → CloseFraction h (v.num k) (v.den k)
      (visible C A.atoms a b k).num (visible C A.atoms a b k).den := by
  obtain ⟨T,ok⟩ := fits a.counts b.counts a.total b.total (OperationalInteriorKL.same_readings C O A.atoms a a)
    (OperationalInteriorKL.same_readings C O A.atoms b b) h
  refine ⟨T,?_⟩
  intro k hk
  obtain ⟨d,eq,hclose⟩ := ok k hk
  by_cases hf : 0 < (cost A.atoms (a.counts k) (b.counts k)).denominator
  · have es : some (RationalKL.finiteValue A.atoms (a.counts k) (b.counts k) (a.total k) (b.total k) hf) = some d :=
      (dite_eq_left hf).symm.trans eq
    cases Option.some.inj es
    unfold visible
    rw [dite_eq_left hf]
    exact hclose
  · have impossible : (none : Option RationalKL.BitValue) = some d := (dite_eq_right hf).symm.trans eq
    cases impossible

end Edition.MeasuredEntropy
#print axioms Edition.MeasuredEntropy.cofinal_digits
#print axioms Edition.MeasuredEntropy.close_digits
