import Edition.HistogramFilter
import Edition.FilterReal
import Edition.WeakHistory
set_option genInjectivity false
namespace Edition.MeasuredEntropy
open Probability OperationalProduct
open OperationalJoin (OrderLaws)
open OperationalReadout (Events Raw)
open ReadoutAccountingComposition (Partition Mark)
open HistogramFilter (Panel Sample)
open FilterReal (Fraction Cut Probe)
universe u v w
variable {S : Type u} {G : Grid S} (C : MarkedOrder G) (O : OrderLaws C)
variable {E : Type v} {K : Type w} {B : Events E} {f : S → S → S}
variable (R : Raw (K:=K) B G.bottom G.top G.join f) (J : PresentedJoin.LocalLaws C)
variable {X : Type} [DecidableEq X] (A : Accounting.Alphabet X) (cell : X → E)
variable (cover : Partition B cell A.atoms B.top) (c : K) (z : Mark R c)
variable (act : ∀ i, i∈A.atoms → C.lt G.bottom (R.read (R.after c z.val z.property) (cell i)))
variable (live : ∀ i, i∈A.atoms → C.lt G.bottom (R.read c (cell i)))

abbrev Windows := Panel C A.atoms (fun i => R.read (R.after c z.val z.property) (cell i)) (fun i => R.read c (cell i))

def digit (a : Sample A.atoms) : Fraction :=
  ⟨HistogramFilter.num A.atoms a,HistogramFilter.den A.atoms a,HistogramFilter.den_pos A.atoms a⟩

/-- The data points are rational enclosures of the actual finite KL of
normalized histograms in two finite families of source neighborhoods. -/
def observations : FilterReal.Basis (Windows C R A cell c z) where
  sample U p := ∃ a : Sample A.atoms, HistogramFilter.accepts C A.atoms U a ∧ digit A a = p
  inhabited U := by
    obtain ⟨a,hit⟩ := HistogramFilter.inhabited_panel C O R J A cell cover c _ live U
    exact ⟨_,a,hit,rfl⟩
  refine U V := by
    refine ⟨HistogramFilter.meet C A.atoms U V,?_⟩
    rintro p ⟨a,hit,eq⟩
    have pair := HistogramFilter.meet_le C A.atoms U V a hit
    exact ⟨⟨a,pair.1,eq⟩,⟨a,pair.2,eq⟩⟩
  oscillation h := by
    obtain ⟨U,bound⟩ := HistogramFilter.small_panel C O A.atoms act live h
    refine ⟨U,?_⟩
    rintro _ _ ⟨a,atA,rfl⟩ ⟨b,atB,rfl⟩
    exact bound a b atA atB

/-- A rounded, located, nonnegative real on the whole strictly positive
finite simplex for the original partition, before and after its refinement. -/
def value : Cut := FilterReal.limit (observations C O R J A cell cover c z act live)

def Reads (v : Cut) := FilterReal.Converges (observations C O R J A cell cover c z act live) v

def Same (a b : Cut) : Prop := ∀ p, (a.lower p ↔ b.lower p) ∧ (a.upper p ↔ b.upper p)

private theorem equivalent_test {a b : Cut} (same : Same a b) {I : Type u} (F : FilterReal.Basis I)
    (hb : FilterReal.Converges F b) : FilterReal.Converges F a :=
  ⟨fun p hit => hb.1 p ((same p).1.mp hit),fun p hit => hb.2 p ((same p).2.mp hit)⟩

/-- A rival real passes all the original observational tests exactly when its
two rational cuts coincide pointwise with the constructed real. Both
existence and uniqueness use only finite observations in Prop. -/
theorem determined (rival : Cut) :
    Reads C O R J A cell cover c z act live rival ↔
      Same rival (value C O R J A cell cover c z act live) :=
  ⟨fun h p => FilterReal.unique _ h p,fun same => equivalent_test same _ (FilterReal.converges _)⟩

theorem measurement : Reads C O R J A cell cover c z act live (value C O R J A cell cover c z act live) :=
  FilterReal.converges _

/-- A nonnegative rational threshold lies strictly below the answer iff
there is a larger rational threshold cleared by every compatible finite
bit observation in some actual panel. -/
theorem lower_iff (p : Fraction) :
    (value C O R J A cell cover c z act live).lower (.nonnegative p) ↔
      ∃ r, p.lt r ∧ ∃ W : Windows C R A cell c z, ∀ a : Sample A.atoms,
        HistogramFilter.accepts C A.atoms W a → r.lt (digit A a) := by
  apply (FilterReal.observed_lower _ p).trans
  constructor
  · rintro ⟨r,lt,W,ok⟩
    exact ⟨r,lt,W,fun a h => ok _ ⟨a,h,rfl⟩⟩
  · rintro ⟨r,lt,W,ok⟩
    exact ⟨r,lt,W,fun _ ⟨a,h,eq⟩ => eq ▸ ok a h⟩

end Edition.MeasuredEntropy
#print axioms Edition.MeasuredEntropy.value
#print axioms Edition.MeasuredEntropy.determined
#print axioms Edition.MeasuredEntropy.measurement
#print axioms Edition.MeasuredEntropy.lower_iff
