import Edition.ReaderSection
set_option genInjectivity false

namespace Edition.PresentedJoin
open Probability
open OperationalJoin (OrderLaws Domain Box Fits SumRep markAboveFloor)
universe u v w
variable {S : Type u} {G : Grid S}

/-- Laws of a domain-restricted graph before interpreting closedness. -/
structure LocalLaws (C : MarkedOrder G) : Prop where
  down : ∀ {x y a b}, Domain G x y → C.le a x → C.le b y → Domain G a b
  continuous : ∀ {x y z}, G.join x y z → ∀ W, Box C z W →
    ∃ U V, Box C x U ∧ Box C y V ∧ ∀ a b c, U a → V b → G.join a b c → W c
  cap : ∀ {d i j}, i ≤ d+1 → j ≤ d+1 →
    Domain G (G.mark d i) (G.mark d j) → i+j ≤ d+1
  insert : ∀ {d i j}, i+j ≤ d+1 → G.join (G.mark d i) (G.mark d j) (G.mark d (i+j))

/-- The tagged source provides a total join representative, reads its value
on the admitted domain, and declares the complement of that domain open. -/
structure Presentation (C : MarkedOrder G) extends LocalLaws C where
  value : S → S → S
  agrees : ∀ {x y z}, G.join x y z → value x y = z
  openOutside : ∀ x y, (¬ Domain G x y) → ∃ U V, Box C x U ∧ Box C y V ∧
    ∀ a b, U a → V b → ¬ Domain G a b

theorem domainFits (C : MarkedOrder G) (J : LocalLaws C) {x y}
    (h : Domain G x y) : Fits (sourceCut C x) (sourceCut C y) :=
  fun _ _ _ a b => J.cap a.1 b.1 (J.down h a.2 b.2)

private theorem rowInBox (C : MarkedOrder G) (O : OrderLaws C) {x y U V}
    (bu : Box C x U) (bv : Box C y V) (d i j : Nat) (hi : i ≤ d+1) (hj : j ≤ d+1)
    (ix : C.le (G.mark d i) x) (jy : C.le (G.mark d j) y) :
    ∃ e k l, k ≤ e+1 ∧ l ≤ e+1 ∧ C.le (G.mark d i) (G.mark e k) ∧
    C.le (G.mark d j) (G.mark e l) ∧ C.le (G.mark e k) x ∧ C.le (G.mark e l) y ∧
    U (G.mark e k) ∧ V (G.mark e l) := by
  obtain ⟨a,m,hm,im,mx,wu⟩ := markAboveFloor C O bu d i hi ix
  obtain ⟨b,n,hn,jn,ny,wv⟩ := markAboveFloor C O bv d j hj jy
  obtain ⟨e,k,l,hk,hl,em,en⟩ := commonDenom C a m b n hm hn
  exact ⟨e,k,l,hk,hl,em.symm ▸ im,en.symm ▸ jn,em.symm ▸ mx,en.symm ▸ ny,
    em.symm ▸ wu _ (C.refl _) mx,en.symm ▸ wv _ (C.refl _) ny⟩

private theorem add_dist (a b k : Nat) : (a+b)*k = a*k+b*k := by
  rw [Nat.mul_comm (a+b) k, Nat.mul_add, Nat.mul_comm k a, Nat.mul_comm k b]

private theorem markSum_mono (C : MarkedOrder G) {d i j e k l : Nat}
    (hi : i ≤ d+1) (hj : j ≤ d+1) (hk : k ≤ e+1) (hl : l ≤ e+1)
    (small : i+j ≤ d+1) (big : k+l ≤ e+1)
    (ik : C.le (G.mark d i) (G.mark e k)) (jl : C.le (G.mark d j) (G.mark e l)) :
    C.le (G.mark d (i+j)) (G.mark e (k+l)) := by
  apply (C.markedOrder _ _ _ _ small big).mpr
  rw [add_dist,add_dist]
  exact Nat.add_le_add ((C.markedOrder _ _ _ _ hi hk).mp ik) ((C.markedOrder _ _ _ _ hj hl).mp jl)

/-- The value of every actual admissible join is the least upper bound
of the common-denominator rational sums below its two inputs. -/
theorem result_lub (C : MarkedOrder G) (O : OrderLaws C) (J : LocalLaws C)
    {x y z : S} (graph : G.join x y z) (u : S) :
    C.le z u ↔ ∀ d i j, (sourceCut C x).mem d i → (sourceCut C y).mem d j →
      C.le (G.mark d (i+j)) u := by
  have fits := domainFits C J ⟨z,graph⟩
  constructor
  · intro zu d i j ix jy
    apply C.closedOrder
    intro us
    have zs := O.le_lt zu us
    obtain ⟨U,V,bu,bv,inbox⟩ := J.continuous graph _ (.high _ zs)
    obtain ⟨e,k,l,hk,hl,ik,jl,kx,ly,uk,vl⟩ := rowInBox C O bu bv d i j ix.1 jy.1 ix.2 jy.2
    have small := fits d i j ix jy
    have big := fits e k l ⟨hk,kx⟩ ⟨hl,ly⟩
    exact C.incompatible (inbox _ _ _ uk vl (J.insert big)) (markSum_mono C ix.1 jy.1 hk hl small big ik jl)
  · intro major
    apply C.closedOrder
    intro uz
    obtain ⟨U,V,bu,bv,inbox⟩ := J.continuous graph _ (.low _ uz)
    have bottom (a : S) : C.le (G.mark 0 0) a := (G.first 0).symm ▸ C.bottom_le a
    obtain ⟨e,k,l,hk,hl,_,_,kx,ly,uk,vl⟩ :=
      rowInBox C O bu bv 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (bottom x) (bottom y)
    have big := fits e k l ⟨hk,kx⟩ ⟨hl,ly⟩
    exact C.incompatible (inbox _ _ _ uk vl (J.insert big)) (major e k l ⟨hk,kx⟩ ⟨hl,ly⟩)

theorem graph_sum (C : MarkedOrder G) (O : OrderLaws C) (J : LocalLaws C)
    {x y z : S} (graph : G.join x y z) : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z) := by
  have fits := domainFits C J ⟨z,graph⟩
  refine ⟨fits, ?_⟩
  intro e n hn
  refine (sourceCut_upperBound C z e n hn).trans ((result_lub C O J graph _).trans ?_)
  exact ⟨fun h d i j a b => (C.markedOrder _ _ _ _ (fits _ _ _ a b) hn).mp (h _ _ _ a b),
    fun h d i j a b => (C.markedOrder _ _ _ _ (fits _ _ _ a b) hn).mpr (h _ _ _ a b)⟩




variable (C : MarkedOrder G) (O : OrderLaws C) (P : Presentation C)

include O P in
theorem fits_iff_not_outside (x y : S) :
    Fits (sourceCut C x) (sourceCut C y) ↔ ¬¬Domain G x y := by
  constructor
  · intro fits outside
    obtain ⟨U,V,u,v,dis⟩ := P.openOutside x y outside
    have bot (s : S) : C.le (G.mark 0 0) s := (G.first 0).symm ▸ C.bottom_le s
    obtain ⟨d,i,j,hi,hj,_,_,ix,jy,ui,vj⟩ := rowInBox C O u v 0 0 0
      (Nat.zero_le _) (Nat.zero_le _) (bot x) (bot y)
    exact dis _ _ ui vj ⟨_,P.insert (fits d i j ⟨hi,ix⟩ ⟨hj,jy⟩)⟩
  · intro nn d i j a b
    apply Nat.le_of_not_gt
    intro bad
    exact nn (fun h => Nat.not_lt_of_ge (domainFits C P.toLocalLaws h d i j a b) bad)

private theorem stableUpper (c : LocatedUnitCut) (k v : Nat) :
    (¬¬upperBound c k v) → upperBound c k v := by
  intro nn d i m
  exact Nat.le_of_not_gt (fun bad => nn (fun ub => Nat.not_lt_of_ge (ub d i m) bad))

theorem stableSum (a b c : LocatedUnitCut) :
    (¬¬SumRep a b c) → SumRep a b c := by
  intro nn
  constructor
  · intro d i j l r
    exact Nat.le_of_not_gt (fun bad => nn (fun rep => Nat.not_lt_of_ge (rep.1 d i j l r) bad))
  · intro k v hv
    constructor
    · intro ub d i j l r
      apply Nat.le_of_not_gt
      intro bad
      exact nn (fun rep => Nat.not_lt_of_ge (((rep.2 k v hv).mp ub) d i j l r) bad)
    · intro ub
      exact stableUpper _ _ _ (fun notub => nn (fun rep => notub ((rep.2 k v hv).mpr ub)))

/-- Only the truth status of the input-domain predicate is completed. On all
admitted inputs the value, output type, and finite operations are unchanged. -/
def hull : Grid S where
  bottom := G.bottom
  top := G.top
  mark := G.mark
  join x y z := (¬¬Domain G x y) ∧ P.value x y = z
  first := G.first
  last := G.last
  step d k hk := ⟨fun n => n ⟨_,G.step d k hk⟩,P.agrees (G.step d k hk)⟩

def hullOrder : MarkedOrder (hull C P) where
  le := C.le
  lt := C.lt
  refl := C.refl
  bottom_le := C.bottom_le
  trans := C.trans
  antisymm := C.antisymm
  closedOrder := C.closedOrder
  locate := C.locate
  weak := C.weak
  incompatible := C.incompatible
  between := C.between
  markedOrder := C.markedOrder

include O in
theorem hullLaws : OrderLaws (hullOrder C P) := ⟨O.lt_le,O.le_lt⟩

theorem toHull {x y z : S} (h : G.join x y z) : (hull C P).join x y z :=
  ⟨fun n => n ⟨_,h⟩, P.agrees h⟩

include O in
theorem hullSum {x y z : S} (h : (hull C P).join x y z) :
    SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z) := by
  apply stableSum
  intro bad
  apply h.1
  rintro ⟨v,graph⟩
  have eq := (P.agrees graph).symm.trans h.2
  exact bad (eq ▸ graph_sum C O P.toLocalLaws graph)

/-- Relative closure from the open-complement reading of the tagged domain.
This conclusion concerns the hull and does not assert the original predicate
for an independently presented point on its nonrational boundary. -/
theorem hullClosed (x y : S) (hit : ∀ U V, Box C x U → Box C y V →
    ∃ a b, U a ∧ V b ∧ Domain (hull C P) a b) :
    Domain (hull C P) x y := by
  refine ⟨P.value x y,?_,rfl⟩
  intro absent
  obtain ⟨U,V,u,v,out⟩ := P.openOutside x y absent
  obtain ⟨a,b,ua,vb,_,nn,_⟩ := hit _ _ u v
  exact nn (out _ _ ua vb)

end Edition.PresentedJoin
