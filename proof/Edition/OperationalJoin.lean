import Edition.JoinDensity
import Edition.ScalarDetermination
import Edition.OperationalReadout
set_option genInjectivity false

namespace Edition.OperationalJoin
open Probability
universe u v w
variable {S : Type u} {G : Grid S}

/-- Finite intersections of open order rays containing the indicated point. -/
inductive Box (C : MarkedOrder G) (x : S) : (S → Prop) → Prop where
  | whole : Box C x (fun _ => True)
  | low (a : S) (h : C.lt a x) : Box C x (C.lt a)
  | high (a : S) (h : C.lt x a) : Box C x (fun y => C.lt y a)
  | meet {U V} : Box C x U → Box C x V → Box C x (fun y => U y ∧ V y)

structure OrderLaws (C : MarkedOrder G) : Prop where
  lt_le : ∀ {a b c}, C.lt a b → C.le b c → C.lt a c
  le_lt : ∀ {a b c}, C.le a b → C.lt b c → C.lt a c

abbrev Domain (G : Grid S) (x y : S) := ∃ z, G.join x y z

/-- Downward closure, closedness and relative
continuity, with the release's two subdivision clauses in common-row form. -/
structure PartialLaws (C : MarkedOrder G) : Prop where
  down : ∀ {x y a b}, Domain G x y → C.le a x → C.le b y → Domain G a b
  closed : ∀ x y, (∀ U V, Box C x U → Box C y V →
    ∃ a b, U a ∧ V b ∧ Domain G a b) → Domain G x y
  continuous : ∀ {x y z}, G.join x y z → ∀ W, Box C z W →
    ∃ U V, Box C x U ∧ Box C y V ∧ ∀ a b c, U a → V b → G.join a b c → W c
  cap : ∀ {d i j}, i ≤ d+1 → j ≤ d+1 →
    Domain G (G.mark d i) (G.mark d j) → i+j ≤ d+1
  insert : ∀ {d i j}, i+j ≤ d+1 → G.join (G.mark d i) (G.mark d j) (G.mark d (i+j))

/-- Every order box can be approached from below while keeping an already
specified rational floor. The returned whole interval stays in the box. -/
theorem markAboveFloor (C : MarkedOrder G) (O : OrderLaws C) {x U} (box : Box C x U)
    (d i : Nat) (valid : i ≤ d+1) (floor : C.le (G.mark d i) x) :
    ∃ e k, k ≤ e+1 ∧ C.le (G.mark d i) (G.mark e k) ∧ C.le (G.mark e k) x ∧
      ∀ y, C.le (G.mark e k) y → C.le y x → U y := by
  induction box generalizing d i with
  | whole => exact ⟨d,i,valid,C.refl _,floor,fun _ _ _ => True.intro⟩
  | high a h => exact ⟨d,i,valid,C.refl _,floor,fun _ _ yx => O.le_lt yx h⟩
  | low a h =>
    obtain ⟨e,k,hk,ak,kx⟩ := C.between h
    cases Nat.le_total (i*(e+1)) (k*(d+1)) with
    | inl ord => exact ⟨e,k,hk,(C.markedOrder _ _ _ _ valid hk).mpr ord,
        C.weak kx,fun _ ky _ => O.lt_le ak ky⟩
    | inr ord =>
      have ki := (C.markedOrder _ _ _ _ hk valid).mpr ord
      exact ⟨d,i,valid,C.refl _,floor,fun _ iy _ => O.lt_le ak (C.trans ki iy)⟩
  | meet _ _ iu iv =>
    obtain ⟨e,k,hk,ik,kx,upper⟩ := iu d i valid floor
    obtain ⟨f,m,hm,km,mx,upper'⟩ := iv e k hk kx
    exact ⟨f,m,hm,C.trans ik km,mx,fun _ my yx =>
      ⟨upper _ (C.trans km my) yx,upper' _ my yx⟩⟩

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

/-- Every pair of lower rational probes sums to at most one. -/
def Fits (a b : LocatedUnitCut) : Prop :=
  ∀ d i j, a.mem d i → b.mem d j → i+j ≤ d+1

/-- An upper probe for the ordinary sum of the two lower cuts. The
inequality is cross-multiplication of (i+j)/(d+1) ≤ n/(e+1). -/
def SumUpper (a b : LocatedUnitCut) (e n : Nat) : Prop :=
  ∀ d i j, a.mem d i → b.mem d j → (i+j)*(e+1) ≤ n*(d+1)

/-- Normalized addition as equality of all rational upper observations. -/
def SumRep (a b c : LocatedUnitCut) : Prop :=
  Fits a b ∧ ∀ e n, n ≤ e+1 → (upperBound c e n ↔ SumUpper a b e n)

theorem domain_iff (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C) (x y : S) :
    Domain G x y ↔ Fits (sourceCut C x) (sourceCut C y) := by
  constructor
  · intro h d i j hi hj
    exact J.cap hi.1 hj.1 (J.down h hi.2 hj.2)
  · intro fits
    apply J.closed
    intro U V bu bv
    have bottom (a : S) : C.le (G.mark 0 0) a := (G.first 0).symm ▸ C.bottom_le a
    obtain ⟨d,i,j,hi,hj,_,_,ix,jy,ui,vj⟩ :=
      rowInBox C O bu bv 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (bottom x) (bottom y)
    exact ⟨_,_,ui,vj,_,J.insert (fits d i j ⟨hi,ix⟩ ⟨hj,jy⟩)⟩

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
theorem result_lub (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {x y z : S} (graph : G.join x y z) (u : S) :
    C.le z u ↔ ∀ d i j, (sourceCut C x).mem d i → (sourceCut C y).mem d j →
      C.le (G.mark d (i+j)) u := by
  have fits := (domain_iff C O J x y).mp ⟨z,graph⟩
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

theorem graph_sum (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {x y z : S} (graph : G.join x y z) : SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z) := by
  have fits := (domain_iff C O J _ _).mp ⟨z,graph⟩
  refine ⟨fits, ?_⟩
  intro e n hn
  refine (sourceCut_upperBound C z e n hn).trans ((result_lub C O J graph _).trans ?_)
  exact ⟨fun h d i j a b => (C.markedOrder _ _ _ _ (fits _ _ _ a b) hn).mp (h _ _ _ a b),
    fun h d i j a b => (C.markedOrder _ _ _ _ (fits _ _ _ a b) hn).mpr (h _ _ _ a b)⟩

/-- Any proposed sum cut is represented by exactly the observed output
when the source pair is admissible. -/
theorem graph_iff (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C) (x y z : S) :
    G.join x y z ↔ SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z) := by
  refine ⟨graph_sum C O J,?_⟩
  intro rep
  obtain ⟨w,hw⟩ := (domain_iff C O J x y).mpr rep.1
  have rep' := graph_sum C O J hw
  have agree := (coordinateDetermined C w (sourceCut C z)).mpr (fun e n hn =>
    ((rep.2 _ _ hn).trans (rep'.2 _ _ hn).symm).trans (sourceCut_upperBound C w e n hn))
  have eq := C.antisymm ((sourceCut_order C w z).mp agree.1) ((sourceCut_order C z w).mp agree.2)
  exact eq ▸ hw

/-- A closed lower cut, computed solely from rational arithmetic on the
two operand cuts. Valid probes belong exactly when every upper probe for
their sum bounds them. -/
def SumLower (a b : LocatedUnitCut) (d i : Nat) : Prop :=
  i ≤ d+1 ∧ ∀ e k, k ≤ e+1 → SumUpper a b e k → i*(e+1) ≤ k*(d+1)

theorem sumLower_iff (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {x y z : S} (hz : G.join x y z) (d i : Nat) :
    SumLower (sourceCut C x) (sourceCut C y) d i ↔ (sourceCut C z).mem d i := by
  have rep := graph_sum C O J hz
  constructor
  · intro h
    refine ⟨h.1, C.closedOrder ?_⟩
    intro zi
    obtain ⟨e,k,hk,zk,ki⟩ := C.between zi
    have upper := (rep.2 e k hk).mp ((sourceCut_upperBound C z e k hk).mpr (C.weak zk))
    exact C.incompatible ki ((C.markedOrder _ _ _ _ h.1 hk).mpr (h.2 e k hk upper))
  · intro h
    exact ⟨h.1,fun e k hk upper => (rep.2 e k hk).mpr upper d i h⟩

private def cutFromPredicate (P : Nat → Nat → Prop)
    (model : ∃ c : LocatedUnitCut, ∀ d i, P d i ↔ c.mem d i) : LocatedUnitCut where
  mem := P
  atZero := by obtain ⟨c,eqv⟩ := model; exact (eqv _ _).mpr c.atZero
  bounded := by intro d i h; obtain ⟨c,eqv⟩ := model; exact c.bounded ((eqv _ _).mp h)
  lower := by
    intro d i e k hi ik hk
    obtain ⟨c,eqv⟩ := model
    exact (eqv _ _).mpr (c.lower _ _ _ _ hi ik ((eqv _ _).mp hk))
  located := by
    intro d i e k hi hk ik
    obtain ⟨c,eqv⟩ := model
    cases c.located d i e k hi hk ik with
    | inl l => exact .inl ((eqv _ _).mpr l)
    | inr r => exact .inr (fun h => r ((eqv _ _).mp h))

/-- The cut's membership formula depends only on the inputs. The
existential source output proves locatedness without choosing an output. -/
def sumCut (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C) (x y : S)
    (fits : Fits (sourceCut C x) (sourceCut C y)) : LocatedUnitCut :=
  cutFromPredicate (SumLower (sourceCut C x) (sourceCut C y)) (by
    obtain ⟨z,hz⟩ := (domain_iff C O J x y).mpr fits
    exact ⟨sourceCut C z,sumLower_iff C O J hz⟩)

theorem calibrated_graph_iff (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    (x y z : S) : G.join x y z ↔
    ∃ h : Fits (sourceCut C x) (sourceCut C y),
      ∀ d i, (sourceCut C z).mem d i ↔ (sumCut C O J x y h).mem d i := by
  constructor
  · intro h
    exact ⟨(domain_iff C O J _ _).mp ⟨_,h⟩,fun d i => (sumLower_iff C O J h d i).symm⟩
  · rintro ⟨fits,obs⟩
    obtain ⟨w,hw⟩ := (domain_iff C O J _ _).mpr fits
    have same (d i : Nat) : (sourceCut C z).mem d i ↔ (sourceCut C w).mem d i :=
      (obs d i).trans (sumLower_iff C O J hw d i)
    have eqv : SameCut (sourceCut C w) (sourceCut C z) :=
      ⟨fun _ _ _ high d i m => high d i ((same d i).mpr m),
       fun _ _ _ high d i m => high d i ((same d i).mp m)⟩
    exact (C.antisymm ((sourceCut_order C _ _).mp eqv.1) ((sourceCut_order C _ _).mp eqv.2)) ▸ hw

theorem functional (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {x y a b : S} (ha : G.join x y a) (hb : G.join x y b) : a = b := by
  have h1 := result_lub C O J ha
  have h2 := result_lub C O J hb
  exact C.antisymm ((h1 b).mpr ((h2 b).mp (C.refl b))) ((h2 a).mpr ((h1 a).mp (C.refl a)))

private theorem mixedRow (C : MarkedOrder G) (d i e j : Nat)
    (hi : i ≤ d+1) (hj : j ≤ e+1) :
    let D := d*(e+1)+e
    D+1 = (d+1)*(e+1) ∧ i*(e+1) ≤ D+1 ∧ j*(d+1) ≤ D+1 ∧
      G.mark d i = G.mark D (i*(e+1)) ∧ G.mark e j = G.mark D (j*(d+1)) := by
  let D := d*(e+1)+e
  have hD : D+1 = (d+1)*(e+1) := by
    change d*(e+1)+e+1 = (d+1)*(e+1)
    rw [Nat.succ_mul,Nat.add_assoc]
  have ki : i*(e+1) ≤ D+1 := hD.symm ▸ Nat.mul_le_mul_right _ hi
  have lj : j*(d+1) ≤ D+1 := by rw [hD,Nat.mul_comm (d+1)]; exact Nat.mul_le_mul_right _ hj
  have same (p k N v : Nat) (hp : k ≤ p+1) (hv : v ≤ N+1) (eqn : k*(N+1) = v*(p+1)) :
      G.mark p k = G.mark N v :=
    C.antisymm ((C.markedOrder _ _ _ _ hp hv).mpr (Nat.le_of_eq eqn))
      ((C.markedOrder _ _ _ _ hv hp).mpr (Nat.le_of_eq eqn.symm))
  have ei := same d i D _ hi ki (by rw [hD,Arithmetic.mul_assoc,Nat.mul_comm (e+1) (d+1)])
  have ej := same e j D _ hj lj (by rw [hD,Arithmetic.mul_assoc])
  exact ⟨hD,ki,lj,ei,ej⟩

/-- Fractions with unrelated denominators, including equality at the cap.
The numerator of their sum is i(e+1) + j(d+1). -/
theorem mixed_domain_iff (C : MarkedOrder G) (J : PartialLaws C) (d i e j : Nat)
    (hi : i ≤ d+1) (hj : j ≤ e+1) :
    Domain G (G.mark d i) (G.mark e j) ↔ i*(e+1)+j*(d+1) ≤ (d+1)*(e+1) := by
  let D := d*(e+1)+e
  obtain ⟨hD,ki,lj,ei,ej⟩ := mixedRow C d i e j hi hj
  constructor
  · intro h
    have source : Domain G (G.mark D (i*(e+1))) (G.mark D (j*(d+1))) := ei ▸ ej ▸ h
    exact hD ▸ J.cap ki lj source
  · intro h
    have sum := J.insert (d := D) (hD.symm ▸ h : i*(e+1)+j*(d+1) ≤ D+1)
    exact ⟨_,ei.symm ▸ ej.symm ▸ sum⟩

/-- The full mixed-denominator graph, including its output on the unit face. -/
theorem mixed_graph_iff (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    (d i e j : Nat) (hi : i ≤ d+1) (hj : j ≤ e+1) (z : S) :
    G.join (G.mark d i) (G.mark e j) z ↔
      i*(e+1)+j*(d+1) ≤ (d+1)*(e+1) ∧
      z = G.mark (d*(e+1)+e) (i*(e+1)+j*(d+1)) := by
  let D := d*(e+1)+e
  obtain ⟨hD,_,_,ei,ej⟩ := mixedRow C d i e j hi hj
  have known (cap : i*(e+1)+j*(d+1) ≤ (d+1)*(e+1)) :
      G.join (G.mark d i) (G.mark e j) (G.mark D (i*(e+1)+j*(d+1))) :=
    ei.symm ▸ ej.symm ▸ J.insert (d := D) (hD.symm ▸ cap)
  constructor
  · intro h
    have cap := (mixed_domain_iff C J d i e j hi hj).mp ⟨_,h⟩
    exact ⟨cap,functional C O J h (known cap)⟩
  · intro h
    exact h.2.symm ▸ known h.1

/-- Scale to a row of length 5(d+1). A positive numerator k+1
becomes 5k+5. The tick 5k+3 lies strictly below the old mark.
The intervening tick 5k+4 lets located comparison certify strictness. -/
private theorem shave (C : MarkedOrder G) (d k : Nat) (hk : k+1 ≤ d+1) :
    k*5+3 ≤ (d*5+4)+1 ∧ C.lt (G.mark (d*5+4) (k*5+3)) (G.mark d (k+1)) := by
  let D := d*5+4
  let low := k*5+3
  have len : D+1 = (d+1)*5 := (Nat.succ_mul d 5).symm
  have scaled : low+2 = (k+1)*5 := (Nat.succ_mul k 5).symm
  have hi : low+2 ≤ D+1 := scaled.symm ▸ len.symm ▸ Nat.mul_le_mul_right 5 hk
  have mid : low+1 ≤ D+1 := Nat.le_trans (Nat.le_succ _) hi
  have lo : low ≤ D+1 := Nat.le_trans (Nat.le_succ _) mid
  have cross : (low+2)*(d+1) = (k+1)*(D+1) := by
    rw [scaled,len,Arithmetic.mul_assoc,Nat.mul_comm 5 (d+1)]
  have idMark := C.antisymm ((C.markedOrder D (low+2) d (k+1) hi hk).mpr (Nat.le_of_eq cross))
    ((C.markedOrder d (k+1) D (low+2) hk hi).mpr (Nat.le_of_eq cross.symm))
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (low+1)) (Nat.zero_lt_succ D)
  cases C.locate (G.mark D low) D (low+1) D (low+2) mid hi strict with
  | inl wrong =>
    have bad := Nat.le_of_mul_le_mul_right ((C.markedOrder D (low+1) D low mid lo).mp wrong)
      (Nat.zero_lt_succ D)
    exact False.elim (Nat.not_succ_le_self low bad)
  | inr good => exact ⟨lo,idMark ▸ good⟩

/-- Every overflowing pair of weak lower probes gives a common row of
strict lower probes which still overflows. In particular the input cap
has a genuine open exterior even at grid coordinates. -/
theorem strictOverflow (C : MarkedOrder G) (O : OrderLaws C) {x y : S}
    (d i j : Nat) (ix : (sourceCut C x).mem d i) (jy : (sourceCut C y).mem d j)
    (over : d+1 < i+j) :
    ∃ e k l, k ≤ e+1 ∧ l ≤ e+1 ∧ C.lt (G.mark e k) x ∧ C.lt (G.mark e l) y ∧ e+1 < k+l := by
  cases i with
  | zero => rw [Nat.zero_add] at over; exact False.elim (Nat.not_le_of_gt over jy.1)
  | succ i =>
    cases j with
    | zero => exact False.elim (Nat.not_le_of_gt over ix.1)
    | succ j =>
      obtain ⟨h1, h2⟩ := shave C d i ix.1
      obtain ⟨h3, h4⟩ := shave C d j jy.1
      refine ⟨d*5+4,i*5+3,j*5+3,h1,h3,O.lt_le h2 ix.2,O.lt_le h4 jy.2,?_⟩
      have prior : d+1 ≤ i+j+1 := by
        rw [Nat.succ_add] at over
        exact Nat.le_of_succ_le_succ over
      have scaled := Nat.mul_le_mul_right 5 prior
      have cap : (d*5+4)+1 = (d+1)*5 := (Nat.succ_mul d 5).symm
      have excess : (i*5+3)+(j*5+3) = ((i+j+1)*5)+1 := by
        rw [Nat.succ_mul,add_dist]
        change (i*5+3)+(j*5+3) = (i*5+j*5)+6
        rw [Nat.add_assoc (i*5) 3 _, Nat.add_left_comm 3 (j*5) 3, Nat.add_assoc]
      rw [cap,excess]
      exact Nat.lt_of_le_of_lt scaled (Nat.lt_succ_self _)

theorem domain_of_dn_adherent (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C) (x y : S)
    (hits : ∀ U V, Box C x U → Box C y V → ¬¬(∃ a b, U a ∧ V b ∧ Domain G a b)) :
    Domain G x y := by
  apply (domain_iff C O J x y).mpr
  intro d i j ix jy
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨e,k,l,hk,hl,kx,ly,over⟩ := strictOverflow C O d i j ix jy bad
  apply hits _ _ (.low _ kx) (.low _ ly)
  rintro ⟨a,b,ka,lb,hab⟩
  exact Nat.not_le_of_gt over (J.cap hk hl (J.down hab (C.weak ka) (C.weak lb)))

private theorem multiple_sum {Y : Type v} (A : OrderedAddition Y)
    (az : ∀ t, A.add t A.zero = t)
    (assoc : ∀ t u v, A.add (A.add t u) v = A.add t (A.add u v))
    (r : Y) (i j : Nat) : multiple A r (i+j) = A.add (multiple A r i) (multiple A r j) := by
  induction j with
  | zero => exact (az _).symm
  | succ j ih => exact (congrArg (fun t => A.add t r) ih).trans (assoc _ _ _)

/-- A continuous numerical evaluation of the marked coordinate carries
every genuine graph triple to ordinary addition. The calibration only
assigns integer multiples of a row unit to its finite list of marks.
Separation is needed only for strictly separated values. -/
theorem evaluated_additive (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {Y : Type v} (A : OrderedAddition Y) (M : Neighborhoods Y) (v : S → Y)
    (az : ∀ t, A.add t A.zero = t)
    (assoc : ∀ t u w, A.add (A.add t u) w = A.add t (A.add u w))
    (row : ∀ d, ∃ r, ∀ i, i ≤ d+1 → v (G.mark d i) = multiple A r i)
    (cont : ∀ x U, M.near (v x) U → ∃ V, Box C x V ∧ ∀ a, V a → U (v a))
    (sumCont : ∀ a b U, M.near (A.add a b) U → ∃ V W,
      M.near a V ∧ M.near b W ∧ ∀ p q, V p → W q → U (A.add p q))
    (sep : ∀ {a b}, A.lt a b → ∃ U V, M.near a U ∧ M.near b V ∧ ∀ t, U t → V t → False) :
    Additive G A v := by
  intro x y z h
  have fits := (domain_iff C O J x y).mp ⟨z,h⟩
  have common (U V : Y → Prop) (hu : M.near (v z) U) (hv : M.near (A.add (v x) (v y)) V) :
      ∃ t, U t ∧ V t := by
    obtain ⟨W,bw,evalW⟩ := cont z U hu
    obtain ⟨P,Q,bp,bq,out⟩ := J.continuous h W bw
    obtain ⟨L,R,nearL,nearR,add⟩ := sumCont _ _ V hv
    obtain ⟨T,bt,left⟩ := cont _ L nearL
    obtain ⟨Z,bz,right⟩ := cont _ R nearR
    have bottom (a : S) : C.le (G.mark 0 0) a := (G.first 0).symm ▸ C.bottom_le a
    obtain ⟨d,i,j,hi,hj,_,_,ix,jy,⟨pi,ti⟩,⟨qj,zj⟩⟩ :=
      rowInBox C O (.meet bp bt) (.meet bq bz) 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (bottom x) (bottom y)
    have cap := fits _ _ _ ⟨hi,ix⟩ ⟨hj,jy⟩
    obtain ⟨r,marks⟩ := row d
    have eqv : v (G.mark d (i+j)) = A.add (v (G.mark d i)) (v (G.mark d j)) := by
      rw [marks _ cap, marks _ hi, marks _ hj, multiple_sum A az assoc]
    exact ⟨_, evalW _ (out _ _ _ pi qj (J.insert cap)),
      eqv.symm ▸ add _ _ (left _ ti) (right _ zj)⟩
  apply A.tight
  · intro gap
    obtain ⟨U,V,hu,hv,dis⟩ := sep gap
    obtain ⟨t,tu,tv⟩ := common U V hu hv
    exact dis t tu tv
  · intro gap
    obtain ⟨V,U,hv,hu,dis⟩ := sep gap
    obtain ⟨t,tu,tv⟩ := common U V hu hv
    exact dis t tv tu

theorem disjointRead_sum (C : MarkedOrder G) (O : OrderLaws C) (J : PartialLaws C)
    {E : Type v} {K : Type w} {B : OperationalReadout.Events E} {op : S → S → S}
    (R : OperationalReadout.Raw (K := K) B G.bottom G.top G.join op)
    (c : K) (a b : E) (h : B.disjoint a b) :
    SumRep (sourceCut C (R.read c a)) (sourceCut C (R.read c b))
      (sourceCut C (R.read c (B.union a b))) := graph_sum C O J (R.disjointRead c a b h)

end Edition.OperationalJoin

#print axioms Edition.OperationalJoin.Box
#print axioms Edition.OperationalJoin.OrderLaws
#print axioms Edition.OperationalJoin.Domain
#print axioms Edition.OperationalJoin.PartialLaws
#print axioms Edition.OperationalJoin.markAboveFloor
#print axioms Edition.OperationalJoin.Fits
#print axioms Edition.OperationalJoin.SumUpper
#print axioms Edition.OperationalJoin.SumRep
#print axioms Edition.OperationalJoin.domain_iff
#print axioms Edition.OperationalJoin.result_lub
#print axioms Edition.OperationalJoin.graph_sum
#print axioms Edition.OperationalJoin.graph_iff
#print axioms Edition.OperationalJoin.SumLower
#print axioms Edition.OperationalJoin.sumLower_iff
#print axioms Edition.OperationalJoin.sumCut
#print axioms Edition.OperationalJoin.calibrated_graph_iff
#print axioms Edition.OperationalJoin.functional
#print axioms Edition.OperationalJoin.mixed_domain_iff
#print axioms Edition.OperationalJoin.mixed_graph_iff
#print axioms Edition.OperationalJoin.strictOverflow
#print axioms Edition.OperationalJoin.domain_of_dn_adherent
#print axioms Edition.OperationalJoin.evaluated_additive
#print axioms Edition.OperationalJoin.disjointRead_sum
