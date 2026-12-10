import Edition.OperationalJoin
import Edition.OrderBasis
import Edition.RationalSection
set_option genInjectivity false

namespace Edition.CalibratedContinuity
open Probability OperationalJoin
universe u v w
variable {S : Type u} {G : Grid S}

private theorem dist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

private theorem sameRow (C : MarkedOrder G) {d i j}
    (hi : i ≤ d+1) (hj : j ≤ d+1) : C.le (G.mark d i) (G.mark d j) ↔ i ≤ j :=
  ⟨fun h => Nat.le_of_mul_le_mul_right ((C.markedOrder _ _ _ _ hi hj).mp h) (Nat.zero_lt_succ _),
   fun h => (C.markedOrder _ _ _ _ hi hj).mpr (Nat.mul_le_mul_right _ h)⟩

private theorem scaleMark (C : MarkedOrder G) (d i D m : Nat)
    (hi : i ≤ d+1) (eqD : D+1 = (d+1)*m) : G.mark d i = G.mark D (i*m) := by
  have valid : i*m ≤ D+1 := eqD.symm ▸ Nat.mul_le_mul_right m hi
  have eqn : i*(D+1) = (i*m)*(d+1) := by
    rw [eqD,Arithmetic.mul_assoc,Nat.mul_comm m (d+1)]
  exact C.antisymm ((C.markedOrder _ _ _ _ hi valid).mpr (Nat.le_of_eq eqn))
    ((C.markedOrder _ _ _ _ valid hi).mpr (Nat.le_of_eq eqn.symm))

theorem strictMark (C : MarkedOrder G) (d i j : Nat) (ij : i < j) (hj : j ≤ d+1) :
    C.lt (G.mark d i) (G.mark d j) := by
  let D := d*2+1
  have eqD : D+1 = (d+1)*2 := (Nat.succ_mul d 2).symm
  have hi := Nat.le_trans (Nat.le_of_lt ij) hj
  have li := scaleMark C d i D 2 hi eqD
  have uj := scaleMark C d j D 2 hj eqD
  have lt2 := Nat.mul_le_mul_right 2 ij
  rw [Nat.succ_mul] at lt2
  have hu : j*2 ≤ D+1 := eqD.symm ▸ Nat.mul_le_mul_right 2 hj
  have hm : i*2+1 ≤ D+1 := Nat.le_trans (Nat.le_succ _) (Nat.le_trans lt2 hu)
  have hl : i*2 ≤ D+1 := Nat.le_trans (Nat.le_succ _) hm
  cases C.locate (G.mark D (i*2)) D (i*2+1) D (j*2) hm hu
      (Nat.mul_lt_mul_of_pos_right lt2 (Nat.zero_lt_succ _)) with
  | inl impossible => exact False.elim (Nat.not_succ_le_self _ ((sameRow C hm hl).mp impossible))
  | inr lt => exact li.symm ▸ uj.symm ▸ lt

private theorem boxMem {C : MarkedOrder G} {x U} (box : Box C x U) : U x := by
  induction box with
  | whole => trivial
  | low _ h | high _ h => exact h
  | meet _ _ a b => exact ⟨a,b⟩

/-- Three ticks of row d+1 enclose every nearby input in an exhibited
order neighborhood. The top and bottom cases have one-sided boxes. -/
def Bracket (C : MarkedOrder G) (d : Nat) (x : S) : Prop :=
  ∃ l h U, l ≤ d+1 ∧ h ≤ d+1 ∧ h ≤ l+3 ∧ Box C x U ∧
    ∀ a, U a → C.le (G.mark d l) a ∧ C.le a (G.mark d h)

theorem meshBracket (C : MarkedOrder G) (O : OrderLaws C) (d : Nat) (x : S) : Bracket C d x := by
  have walk (fuel k : Nat) (sum : k+fuel = d+1) {U} (bu : Box C x U)
      (floor : ∀ a, U a → C.le (G.mark d k) a) : Bracket C d x := by
    induction fuel generalizing k U with
    | zero =>
      exact ⟨k,d+1,U,Nat.le_of_eq sum,Nat.le_refl _,sum ▸ Nat.le_add_right _ 3,bu,
        fun a h => ⟨floor a h,(G.last d).symm ▸ pointBelowTop C a⟩⟩
    | succ n ih =>
      have hk : k ≤ d+1 := sum ▸ Nat.le_add_right k (n+1)
      if size : k+3 ≤ d+1 then
        have h2 := Nat.le_trans (Nat.le_succ (k+2)) size
        cases C.locate x d (k+2) d (k+3) h2 size
            (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.zero_lt_succ _)) with
        | inl left =>
          have strict := O.lt_le (strictMark C d (k+1) (k+2) (Nat.lt_succ_self _) h2) left
          have eqn : (k+1)+n = d+1 := (Nat.succ_add k n).trans sum
          exact ih (k+1) eqn (.low _ strict) (fun _ h => C.weak h)
        | inr right =>
          exact ⟨k,k+3,_,hk,size,Nat.le_refl _,.meet bu (.high _ right),
            fun _ h => ⟨floor _ h.1,C.weak h.2⟩⟩
      else
        exact ⟨k,d+1,U,hk,Nat.le_refl _,Nat.le_of_lt (Nat.lt_of_not_ge size),bu,
          fun a h => ⟨floor a h,(G.last d).symm ▸ pointBelowTop C a⟩⟩
  exact walk (d+1) 0 (Nat.zero_add _) .whole (fun a _ => (G.first d).symm ▸ C.bottom_le a)

private theorem variation (N a b A B : Nat) (ha : a ≤ N) (hB : B ≤ N)
    (spanA : A ≤ a+3) (spanB : B ≤ b+3) : A*B ≤ a*b + N*6 := by
  calc
    A*B ≤ (a+3)*B := Nat.mul_le_mul_right _ spanA
    _ = a*B+B*3 := by rw [dist,Nat.mul_comm 3 B]
    _ ≤ a*(b+3)+N*3 := Nat.add_le_add (Nat.mul_le_mul_left _ spanB) (Nat.mul_le_mul_right _ hB)
    _ = a*b + (a*3+N*3) := by rw [Nat.mul_add,Nat.add_assoc]
    _ ≤ a*b + (N*3+N*3) := Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right 3 ha) _) _
    _ = a*b+N*6 := by rw [← Nat.mul_add]

def MonotonePair (C : MarkedOrder G) (f : S → S → S) : Prop :=
  ∀ {a b c d}, C.le a c → C.le b d → C.le (f a b) (f c d)

def ProductTable (G : Grid S) (f : S → S → S) : Prop :=
  ∀ d i e j, i ≤ d+1 → j ≤ e+1 → f (G.mark d i) (G.mark e j) = G.mark (d*(e+1)+e) (i*j)

private theorem cancelAdd {a b k : Nat} (h : a+k ≤ b+k) : a ≤ b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

/-- A separated pair of output probes has a positive uniform mesh control.
Input boxes come from a row six times finer than the output probe row.
The same boxes handle both directions of the order comparison. -/
theorem resolution (C : MarkedOrder G) (O : OrderLaws C) (f : S → S → S)
    (mono : MonotonePair C f) (table : ProductTable G f)
    (d l u : Nat) (gap : l < u) (hu : u ≤ d+1) (x y : S) :
    ∃ U V, Box C x U ∧ Box C y V ∧
      ∀ a b, U a → V b →
      (C.le (G.mark d u) (f x y) → C.le (G.mark d l) (f a b)) ∧
      (C.le (f x y) (G.mark d l) → C.le (f a b) (G.mark d u)) := by
  let D := d*6+5
  let N := D+1
  let E := D*N+D
  let F := N*6
  have len : N = (d+1)*6 := (Nat.succ_mul d 6).symm
  have sq : E+1 = N*N := by
    change D*(D+1)+D+1 = (D+1)*(D+1)
    rw [Nat.succ_mul D (D+1),Nat.add_assoc]
  have factor : E+1 = (d+1)*F := by
    calc E+1 = N*N := sq
         _ = ((d+1)*6)*N := congrArg (·*N) len
         _ = (d+1)*F := by rw [Arithmetic.mul_assoc,Nat.mul_comm 6 N]
  have hl := Nat.le_trans (Nat.le_of_lt gap) hu
  have lv : l*F ≤ E+1 := factor.symm ▸ Nat.mul_le_mul_right F hl
  have uv : u*F ≤ E+1 := factor.symm ▸ Nat.mul_le_mul_right F hu
  have lowId := scaleMark C d l E F hl factor
  have upId := scaleMark C d u E F hu factor
  have distance : l*F+F ≤ u*F := (Nat.succ_mul l F) ▸ Nat.mul_le_mul_right F gap
  obtain ⟨i,I,U,hi,hI,si,bu,boxx⟩ := meshBracket C O D x
  obtain ⟨j,J,V,hj,hJ,sj,bv,boxy⟩ := meshBracket C O D y
  have lowValid : i*j ≤ E+1 := sq.symm ▸ Nat.mul_le_mul hi hj
  have highValid : I*J ≤ E+1 := sq.symm ▸ Nat.mul_le_mul hI hJ
  have wiggle := variation N i j I J hi hJ si sj
  have bounds (a b : S) (h1 : U a) (h2 : V b) :
      C.le (G.mark E (i*j)) (f a b) ∧ C.le (f a b) (G.mark E (I*J)) := by
    obtain ⟨ia,aI⟩ := boxx a h1
    obtain ⟨jb,bJ⟩ := boxy b h2
    exact ⟨table D i D j hi hj ▸ mono ia jb,table D I D J hI hJ ▸ mono aI bJ⟩
  have center := bounds x y (boxMem bu) (boxMem bv)
  refine ⟨U,V,bu,bv,?_⟩
  intro a b ua vb
  have pair := bounds a b ua vb
  constructor
  · intro uz
    have ut := (sameRow C uv highValid).mp (upId ▸ C.trans uz center.2)
    have lticks := cancelAdd (Nat.le_trans distance (Nat.le_trans ut wiggle))
    exact lowId.symm ▸ C.trans ((sameRow C lv lowValid).mpr lticks) pair.1
  · intro zl
    have tl := (sameRow C lowValid lv).mp (lowId ▸ C.trans center.1 zl)
    have hticks := Nat.le_trans wiggle (Nat.le_trans (Nat.add_le_add_right tl F) distance)
    exact upId.symm ▸ C.trans pair.2 ((sameRow C highValid uv).mpr hticks)

private theorem commonGap (C : MarkedOrder G) {a z : S} (az : C.lt a z) :
    ∃ d i j, i < j ∧ j ≤ d+1 ∧ C.lt a (G.mark d i) ∧ C.lt (G.mark d j) z := by
  obtain ⟨e,m,hm,am,mz⟩ := C.between az
  obtain ⟨k,n,hn,mn,nz⟩ := C.between mz
  obtain ⟨d,i,j,hi,hj,ei,ej⟩ := commonDenom C e m k n hm hn
  have ij : C.lt (G.mark d i) (G.mark d j) := ei.symm ▸ ej.symm ▸ mn
  have cmp : i < j := Nat.lt_of_not_ge (fun opp => C.incompatible ij ((sameRow C hj hi).mpr opp))
  exact ⟨d,i,j,cmp,hj,ei.symm ▸ am,ej.symm ▸ nz⟩

/-- Positive product-topology continuity on the original carrier. Each
output neighborhood receives a pair of actual input boxes. -/
theorem positive_continuity (C : MarkedOrder G) (O : OrderLaws C) (f : S → S → S)
    (mono : MonotonePair C f) (table : ProductTable G f) (x y : S) {W : S → Prop}
    (out : Box C (f x y) W) : ∃ U V, Box C x U ∧ Box C y V ∧ ∀ a b, U a → V b → W (f a b) := by
  generalize eqz : f x y = z at out
  induction out with
  | whole => exact ⟨_,_,.whole,.whole,fun _ _ _ _ => True.intro⟩
  | low a az =>
    obtain ⟨d,i,j,ij,hj,ai,jz⟩ := commonGap C (eqz.symm ▸ az)
    obtain ⟨U,V,bu,bv,near⟩ := resolution C O f mono table d i j ij hj x y
    exact ⟨U,V,bu,bv,fun u v hu hv => O.lt_le ai ((near u v hu hv).1 (C.weak jz))⟩
  | high a za =>
    obtain ⟨d,i,j,ij,hj,zi,ja⟩ := commonGap C (eqz.symm ▸ za)
    obtain ⟨U,V,bu,bv,near⟩ := resolution C O f mono table d i j ij hj x y
    exact ⟨U,V,bu,bv,fun u v hu hv => O.le_lt ((near u v hu hv).2 (C.weak zi)) ja⟩
  | meet _ _ ih1 ih2 =>
    obtain ⟨U,V,bu,bv,p⟩ := ih1
    obtain ⟨A,B,ba,bb,q⟩ := ih2
    exact ⟨_,_,.meet bu ba,.meet bv bb,fun u v hu hv => ⟨p u v hu.1 hv.1,q u v hu.2 hv.2⟩⟩

open OperationalProduct

/-- On the same retained Raw history the rational table is a theorem of
the join, sections and joint operational richness. This obtains ordinary
continuity in the inherited product topology from those data. -/
theorem actual_continuity (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {E : Type v} {K : Type w} {B : OperationalReadout.Events E} {f : S → S → S}
    (R : OperationalReadout.Raw (K := K) B G.bottom G.top G.join f)
    (F : Sections C O f) (D : JointReadings R (topology C O)) :
    Continuous (product (topology C O) (topology C O)).toNeighborhoods
      (topology C O).toNeighborhoods (fun p => f p.1 p.2) := by
  have mono : MonotonePair C f := fun {a b c d} ac bd => C.trans (F.leftMono b ac) (F.rightMono c bd)
  have table := RationalSection.actual_table C O J R F D
  rintro ⟨x,y⟩ W ⟨L,hw,subset⟩
  obtain ⟨U,V,bu,bv,inside⟩ := positive_continuity C O f mono table x y (windowBox C O L hw)
  exact ⟨U,V,boxNear C O bu,boxNear C O bv,fun a b ha hb => subset _ (inside a b ha hb)⟩

end Edition.CalibratedContinuity

#print axioms Edition.CalibratedContinuity.strictMark
#print axioms Edition.CalibratedContinuity.Bracket
#print axioms Edition.CalibratedContinuity.meshBracket
#print axioms Edition.CalibratedContinuity.MonotonePair
#print axioms Edition.CalibratedContinuity.ProductTable
#print axioms Edition.CalibratedContinuity.resolution
#print axioms Edition.CalibratedContinuity.positive_continuity
#print axioms Edition.CalibratedContinuity.actual_continuity
