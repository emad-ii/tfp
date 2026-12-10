import Edition.IntervalRealization
import Edition.HullOperational
set_option genInjectivity false

namespace Edition.IntervalOperations
open Probability OperationalJoin OperationalProduct IntervalRealization

private theorem tr {a b c : Probe} (ab : LE a b) (bc : LE b c) : LE a c :=
  (literal_order _ _).mp (fun p h => (literal_order _ _).mpr bc p ((literal_order _ _).mpr ab p h))
private theorem refl (a : Probe) : LE a a := Nat.le_refl _
private theorem dist (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
private theorem same {d i j : Nat} (hi : i ≤ d+1) (hj : j ≤ d+1) :
    LE ⟨d,i,hi⟩ ⟨d,j,hj⟩ ↔ i ≤ j :=
  ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.zero_lt_succ _), Nat.mul_le_mul_right _⟩
private theorem scale {a : Probe} {D k : Nat} (len : D+1 = Den a*k) :
    let valid : a.num*k ≤ D+1 := len.symm ▸ Nat.mul_le_mul_right k a.valid
    let p : Probe := ⟨D,a.num*k,valid⟩
    LE a p ∧ LE p a := by
  have h : a.num*(D+1) = (a.num*k)*Den a := by rw [len,Arithmetic.mul_assoc,Nat.mul_comm k (Den a)]
  exact ⟨Nat.le_of_eq h,Nat.le_of_eq h.symm⟩

/-- A located cut has on every positive denominator an inhabited lower
probe and a rational upper bound no more than two ticks apart. -/
theorem bracket (a : LocatedUnitCut) (d : Nat) :
    ∃ i I, i ≤ d+1 ∧ I ≤ d+1 ∧ I ≤ i+2 ∧ a.mem d i ∧ upperBound a d I := by
  have walk (left i : Nat) (eqn : i+left=d+1) (low : a.mem d i) :
      ∃ j J, j ≤ d+1 ∧ J ≤ d+1 ∧ J ≤ j+2 ∧ a.mem d j ∧ upperBound a d J := by
    induction left generalizing i with
    | zero =>
      exact ⟨i,d+1,a.bounded low,Nat.le_refl _,eqn ▸ Nat.le_add_right _ 2,low,
        fun e m hm => Nat.mul_comm (e+1) (d+1) ▸ Nat.mul_le_mul_right (d+1) (a.bounded hm)⟩
    | succ n ih =>
      if room : i+2 ≤ d+1 then
        have good := Nat.le_trans (Nat.le_succ (i+1)) room
        cases a.located d (i+1) d (i+2) good room
          (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.zero_lt_succ _)) with
        | inl mem => exact ih _ ((Nat.succ_add i n).trans eqn) mem
        | inr no => exact ⟨i,i+2,a.bounded low,room,Nat.le_refl _,low,fun e j mem =>
            Nat.le_of_not_gt (fun h => no (a.lower _ _ _ _ room (Nat.le_of_lt h) mem))⟩
      else
        exact ⟨i,d+1,a.bounded low,Nat.le_refl _,Nat.le_of_lt (Nat.lt_of_not_ge room),low,
          fun e m hm => Nat.mul_comm (e+1) (d+1) ▸ Nat.mul_le_mul_right (d+1) (a.bounded hm)⟩
  have bot : 0*(0+1) ≤ 0*(d+1) := by rw [Nat.zero_mul]; exact Nat.zero_le _
  exact walk _ 0 (Nat.zero_add _) (a.lower d 0 0 0 (Nat.zero_le _) bot a.atZero)

/-- In each requested row, a finer row bounds the entire generating set
between a member and an upper tick at distance at most one requested tick. -/
def Control (P Q : Probe → Prop) : Prop :=
  ∀ d, ∃ e k l h, e+1 = (d+1)*k ∧ ∃ (hl : l ≤ e+1) (hh : h ≤ e+1),
    h ≤ l+k ∧ P ⟨e,l,hl⟩ ∧ ∀ q, Q q → LE q ⟨e,h,hh⟩

abbrev Envelope (P : Probe → Prop) := Control P P

private def Seen (P : Probe → Prop) (a : Probe) := ∃ r, P r ∧ LE a r

private theorem separate (P Q : Probe → Prop) (env : Control P Q) (a b : Probe) (gap : LT a b) :
    Seen P a ∨ ¬Seen Q b := by
  let D := row a.row b.row
  have len := row_den a.row b.row
  have len' : D+1 = Den b*Den a := len.trans (Nat.mul_comm _ _)
  have iB := len.symm ▸ Nat.mul_le_mul_right (Den b) a.valid
  have jB := len'.symm ▸ Nat.mul_le_mul_right (Den a) b.valid
  let i := a.num*Den b
  let j := b.num*Den a
  let ai : Probe := ⟨D,i,iB⟩
  let bj : Probe := ⟨D,j,jB⟩
  obtain ⟨E,F,L,H,prod,hL,hH,width,point,upper⟩ := env D
  have validI : i*F ≤ E+1 := prod.symm ▸ Nat.mul_le_mul_right F iB
  have validJ : j*F ≤ E+1 := prod.symm ▸ Nat.mul_le_mul_right F jB
  have distance : i*F+F ≤ j*F := (Nat.succ_mul i F) ▸ Nat.mul_le_mul_right F gap
  if yes : i*F ≤ L then
    exact .inl ⟨_,point,tr (scale (a:=a) len).1 (tr (scale (a:=ai) prod).1 ((same validI hL).mpr yes))⟩
  else
    refine .inr ?_
    rintro ⟨r,pr,br⟩
    have jH := tr (scale (a:=bj) prod).2 (tr (scale (a:=b) len').2 (tr br (upper r pr)))
    have tooLow := Nat.add_lt_add_right (Nat.lt_of_not_ge yes) F
    exact Nat.not_le_of_gt tooLow (Nat.le_trans distance (Nat.le_trans ((same validJ hH).mp jH) width))

def hull (P : Probe → Prop) (env : Envelope P) : LocatedUnitCut where
  mem d i := ∃ hi : i ≤ d+1, Seen P ⟨d,i,hi⟩
  atZero := by
    obtain ⟨e,_,l,_,_,hl,_,_,pt,_⟩ := env 0
    exact ⟨Nat.zero_le _,⟨e,l,hl⟩,pt,by change 0*(e+1) ≤ l*1; rw [Nat.zero_mul]; exact Nat.zero_le _⟩
  bounded := fun ⟨h,_⟩ => h
  lower d i e j hi bound := fun ⟨hj,r,pr,l⟩ => ⟨hi,r,pr,tr (a:=⟨d,i,hi⟩) (b:=⟨e,j,hj⟩) bound l⟩
  located d i e j hi hj gap := by
    cases separate P P env ⟨d,i,hi⟩ ⟨e,j,hj⟩ gap with
    | inl l => exact .inl ⟨hi,l⟩
    | inr r => exact .inr (fun ⟨_,h⟩ => r h)

theorem hull_upper (P : Probe → Prop) (env : Envelope P) (q : Probe) :
    UB (hull P env) q ↔ ∀ r, P r → LE r q :=
  ⟨fun h r pr => h r.row r.num ⟨r.valid,r,pr,refl r⟩,
   fun h e j ⟨hj,r,pr,l⟩ => tr (a:=⟨e,j,hj⟩) l (h r pr)⟩

def productProbe (p q : Probe) : Probe :=
  ⟨row p.row q.row,p.num*q.num,(row_den _ _).symm ▸ Nat.mul_le_mul p.valid q.valid⟩

private theorem shuffle (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [Arithmetic.mul_assoc,← Arithmetic.mul_assoc b c d,Nat.mul_comm b c,Arithmetic.mul_assoc,
    ← Arithmetic.mul_assoc]

private theorem prodMono {p q P Q : Probe} (pp : LE p P) (qq : LE q Q) :
    LE (productProbe p q) (productProbe P Q) := by
  change (p.num*q.num)*(row P.row Q.row+1) ≤ (P.num*Q.num)*(row p.row q.row+1)
  rw [row_den,row_den,shuffle,shuffle P.num]
  exact Nat.mul_le_mul pp qq

def Products (a b : LocatedUnitCut) (r : Probe) : Prop :=
  ∃ p q, Mem a p ∧ Mem b q ∧ r = productProbe p q

private theorem variation (n i j I J : Nat) (hi : i ≤ n) (hJ : J ≤ n) (si : I ≤ i+2) (sj : J ≤ j+2) :
    I*J ≤ i*j+n*4 := by
  calc I*J ≤ (i+2)*J := Nat.mul_le_mul_right _ si
       _ = i*J+J*2 := by rw [dist,Nat.mul_comm 2 J]
       _ ≤ i*(j+2)+n*2 := Nat.add_le_add (Nat.mul_le_mul_left _ sj) (Nat.mul_le_mul_right _ hJ)
       _ = i*j+(i*2+n*2) := by rw [Nat.mul_add,Nat.add_assoc]
       _ ≤ i*j+(n*2+n*2) := Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hi) _) _
       _ = i*j+n*4 := by rw [← Nat.mul_add]

private theorem product_control {a b A B : LocatedUnitCut} (ha : cutLE a A) (hb : cutLE b B) :
    Control (Products A B) (Products a b) := by
  intro d
  let D := d*4+3
  let N := D+1
  let E := row D D
  have den : N = (d+1)*4 := (Nat.succ_mul d 4).symm
  have sq : E+1 = N*N := row_den D D
  have factor : E+1 = (d+1)*(N*4) := by
    calc E+1 = N*N := sq
         _ = ((d+1)*4)*N := congrArg (·*N) den
         _ = (d+1)*(N*4) := by rw [Arithmetic.mul_assoc,Nat.mul_comm 4 N]
  obtain ⟨i,I,hi,hI,si,li,uI⟩ := bracket A D
  obtain ⟨j,J,hj,hJ,sj,lj,uJ⟩ := bracket B D
  refine ⟨E,N*4,i*j,I*J,factor,sq.symm ▸ Nat.mul_le_mul hi hj,
    sq.symm ▸ Nat.mul_le_mul hI hJ,variation N i j I J hi hJ si sj,?_,?_⟩
  · exact ⟨⟨D,i,hi⟩,⟨D,j,hj⟩,li,lj,rfl⟩
  · rintro _ ⟨p,q,mp,mq,rfl⟩
    exact prodMono (P:=⟨D,I,hI⟩) (Q:=⟨D,J,hJ⟩) (ha _ _ hI uI _ _ mp) (hb _ _ hJ uJ _ _ mq)

theorem product_envelope (a b : LocatedUnitCut) : Envelope (Products a b) :=
  product_control (cutLE_refl a) (cutLE_refl b)

def productCut (a b : LocatedUnitCut) := hull (Products a b) (product_envelope a b)

theorem product_certificate (a b : LocatedUnitCut) : ProductRep a b (productCut a b) := by
  intro d i hi
  refine (hull_upper _ _ ⟨d,i,hi⟩).trans ?_
  constructor
  · intro h e k f l ek fl
    let p : Probe := ⟨e,k,a.bounded ek⟩
    let q : Probe := ⟨f,l,b.bounded fl⟩
    have bd := h _ ⟨p,q,ek,fl,rfl⟩
    change (k*l)*(d+1) ≤ i*(row e f+1) at bd
    exact row_den e f ▸ bd
  · rintro h _ ⟨p,q,mp,mq,rfl⟩
    change (p.num*q.num)*(d+1) ≤ i*(row p.row q.row+1)
    exact (row_den _ _).symm ▸ h _ _ _ _ mp mq

def Sums (a b : LocatedUnitCut) (r : Probe) : Prop :=
  ∃ i j, a.mem r.row i ∧ b.mem r.row j ∧ r.num = i+j

private theorem sum_control {a b A B : LocatedUnitCut} (fits : Fits A B) (ha : cutLE a A) (hb : cutLE b B) :
    Control (Sums A B) (Sums a b) := by
  intro d
  let D := d*4+3
  have len : D+1 = (d+1)*4 := (Nat.succ_mul d 4).symm
  obtain ⟨i,I,_,hI,si,li,uI⟩ := bracket A D
  obtain ⟨j,J,_,hJ,sj,lj,uJ⟩ := bracket B D
  have lo := fits D i j li lj
  have span : I+J ≤ (i+j)+4 := by
    have bd := Nat.add_le_add si sj
    rw [Nat.add_assoc i 2 _,Nat.add_left_comm 2 j 2,← Nat.add_assoc] at bd
    exact bd
  if cap : I+J ≤ D+1 then
    refine ⟨D,4,i+j,I+J,len,lo,cap,span,⟨i,j,li,lj,rfl⟩,?_⟩
    rintro r ⟨k,l,ak,bl,eqv⟩
    change r.num*(D+1) ≤ (I+J)*(r.row+1)
    rw [eqv,dist,dist]
    exact Nat.add_le_add (ha _ _ hI uI _ _ ak) (hb _ _ hJ uJ _ _ bl)
  else
    refine ⟨D,4,i+j,D+1,len,lo,Nat.le_refl _,Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge cap)) span,
      ⟨i,j,li,lj,rfl⟩,?_⟩
    intro r _
    change r.num*(D+1) ≤ (D+1)*(r.row+1)
    exact Nat.mul_comm (r.row+1) (D+1) ▸ Nat.mul_le_mul_right (D+1) r.valid

theorem sum_envelope (a b : LocatedUnitCut) (fits : Fits a b) : Envelope (Sums a b) :=
  sum_control fits (cutLE_refl a) (cutLE_refl b)

def sumCut (a b : LocatedUnitCut) (fits : Fits a b) := hull (Sums a b) (sum_envelope a b fits)

theorem sum_certificate (a b : LocatedUnitCut) (fits : Fits a b) : SumRep a b (sumCut a b fits) := by
  refine ⟨fits, ?_⟩
  intro e n hn
  refine (hull_upper _ _ ⟨e,n,hn⟩).trans ?_
  constructor
  · intro h d i j ai bj
    exact h ⟨d,i+j,fits d i j ai bj⟩ ⟨i,j,ai,bj,rfl⟩
  · rintro h r ⟨i,j,ai,bj,eqv⟩
    change r.num*(e+1) ≤ n*(r.row+1)
    exact eqv.symm ▸ h r.row i j ai bj

private theorem hull_order {P Q : Probe → Prop} (ep : Envelope P) (eq : Envelope Q)
    (mix : Control P Q) : cutLE (hull Q eq) (hull P ep) := by
  intro d i hi ub e j mem
  let p : Probe := ⟨d,i,hi⟩
  let q : Probe := ⟨e,j,(hull Q eq).bounded mem⟩
  apply Nat.le_of_not_gt
  intro wrong
  obtain ⟨r,pr,rq⟩ := interior (a:=p) (b:=q) wrong
  cases separate P Q mix r q rq with
  | inl early => exact Nat.not_le_of_gt pr (ub r.row r.num ⟨r.valid,early⟩)
  | inr late => obtain ⟨_,seen⟩ := mem; exact late seen

theorem product_mono {a b A B : LocatedUnitCut} (ha : cutLE a A) (hb : cutLE b B) :
    cutLE (productCut a b) (productCut A B) := hull_order _ _ (product_control ha hb)

theorem sum_mono {a b A B : LocatedUnitCut} (small : Fits a b) (large : Fits A B)
    (ha : cutLE a A) (hb : cutLE b B) :
    cutLE (sumCut a b small) (sumCut A B large) := hull_order _ _ (sum_control large ha hb)

/-- Capacity respects all observed input comparisons, including when a
one-sided cut omits a rational boundary. -/
theorem fits_down {a b A B : LocatedUnitCut} (big : Fits A B) (ha : cutLE a A) (hb : cutLE b B) :
    Fits a b := by
  intro d i j ai bj
  let D := d*5+4
  have len : D+1 = (d+1)*5 := (Nat.succ_mul d 5).symm
  obtain ⟨k,K,_,hK,sk,lk,uK⟩ := bracket A D
  obtain ⟨l,L,_,hL,sl,ll,uL⟩ := bracket B D
  have scaled (v h : Nat) (bound : v*(D+1) ≤ h*(d+1)) : v*5 ≤ h := by
    change v*(D+1) ≤ h*(d+1) at bound
    rw [len,Nat.mul_comm (d+1) 5,← Arithmetic.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_right bound (Nat.zero_lt_succ _)
  have ticks := Nat.add_le_add (scaled i K (ha _ _ hK uK _ _ ai)) (scaled j L (hb _ _ hL uL _ _ bj))
  have pool := Nat.le_trans ticks (Nat.add_le_add sk sl)
  rw [Nat.add_assoc k 2 _,Nat.add_left_comm 2 l 2,← Nat.add_assoc,
    ← dist] at pool
  have cap : (i+j)*5 ≤ (d+1)*5+4 :=
    Nat.le_trans pool (Nat.add_le_add_right (len ▸ big D k l lk ll) 4)
  apply Nat.le_of_not_gt
  intro overflow
  have crossed := Nat.mul_le_mul_right 5 overflow
  rw [Nat.succ_mul] at crossed
  exact Nat.not_succ_le_self _ (Nat.le_trans crossed cap)

private theorem equalUpper (a b : LocatedUnitCut) : SameCut a b ↔
    ∀ d i, i ≤ d+1 → (upperBound a d i ↔ upperBound b d i) :=
  ⟨fun h d i hi => ⟨h.2 d i hi,h.1 d i hi⟩,
    fun h => ⟨fun d i hi => (h d i hi).mpr,fun d i hi => (h d i hi).mp⟩⟩

theorem product_iff (a b c : LocatedUnitCut) : ProductRep a b c ↔ SameCut c (productCut a b) := by
  constructor
  · intro h
    exact (equalUpper _ _).mpr (fun d i hi => (h d i hi).trans ((product_certificate a b d i hi).symm))
  · intro same d i hi
    exact ((equalUpper _ _).mp same _ _ hi).trans (product_certificate a b _ _ hi)

theorem sum_iff (a b c : LocatedUnitCut) :
    SumRep a b c ↔ ∃ fit : Fits a b, SameCut c (sumCut a b fit) := by
  constructor
  · intro h
    exact ⟨h.1,(equalUpper _ _).mpr (fun d i hi =>
      (h.2 d i hi).trans ((sum_certificate a b h.1).2 d i hi).symm)⟩
  · rintro ⟨fit,same⟩
    exact ⟨fit,fun d i hi => ((equalUpper _ _).mp same _ _ hi).trans ((sum_certificate a b fit).2 _ _ hi)⟩

private theorem nle_trans {x y z : Name} (xy : NLE x y) (yz : NLE y z) : NLE x z :=
  fun p l => yz p (xy p l)
private theorem ntrans {a b c : Name} (ab : Same a b) (bc : Same b c) : Same a c :=
  ⟨nle_trans ab.1 bc.1,nle_trans bc.2 ab.2⟩
private theorem fsame {a b : LocatedUnitCut} (g : NativeGrid) (h : SameCut a b) : Same (fill g a) (fill g b) :=
  ⟨(fill_order g a b).mpr h.1,(fill_order g b a).mpr h.2⟩

theorem sampled_iff (g : NativeGrid) (z : Name) (a : LocatedUnitCut) :
    SameCut (sample g z) a ↔ Same z (fill g a) := by
  have hz := fill_sample g z
  constructor
  · intro h
    exact ntrans ⟨hz.2,hz.1⟩ (fsame g h)
  · intro h
    have both := ntrans hz h
    exact ⟨(fill_order g _ _).mp both.1,(fill_order g _ _).mp both.2⟩

def multiply (g : NativeGrid) (x y : Name) := fill g (productCut (sample g x) (sample g y))
def add (g : NativeGrid) (x y : Name) (fit : Fits (sample g x) (sample g y)) :=
  fill g (sumCut (sample g x) (sample g y) fit)

theorem native_product_iff (g : NativeGrid) (x y z : Name) :
    ProductRep (sample g x) (sample g y) (sample g z) ↔ Same z (multiply g x y) :=
  (product_iff _ _ _).trans (sampled_iff _ _ _)

theorem native_sum_iff (g : NativeGrid) (x y z : Name) :
    SumRep (sample g x) (sample g y) (sample g z) ↔
      ∃ h : Fits (sample g x) (sample g y), Same z (add g x y h) := by
  refine (sum_iff _ _ _).trans ⟨?_,?_⟩
  · rintro ⟨h,eq⟩; exact ⟨h,(sampled_iff _ _ _).mp eq⟩
  · rintro ⟨h,eq⟩; exact ⟨h,(sampled_iff _ _ _).mpr eq⟩

theorem native_domain_iff (g : NativeGrid) (x y : Name) :
    (∃ z, SumRep (sample g x) (sample g y) (sample g z)) ↔ Fits (sample g x) (sample g y) := by
  refine ⟨fun ⟨_,rep⟩ => rep.1,?_⟩
  intro h
  exact ⟨add g x y h,(native_sum_iff _ _ _ _).mpr ⟨h,fun _ l => l,fun _ l => l⟩⟩

theorem multiply_fill (g : NativeGrid) (a b : LocatedUnitCut) :
    Same (multiply g (fill g a) (fill g b)) (fill g (productCut a b)) := by
  have ha := sample_fill g a
  have hb := sample_fill g b
  exact fsame g ⟨product_mono ha.1 hb.1,product_mono ha.2 hb.2⟩

theorem fits_fill (g : NativeGrid) (a b : LocatedUnitCut) :
    Fits (sample g (fill g a)) (sample g (fill g b)) ↔ Fits a b :=
  ⟨fun h => fits_down h (sample_fill g a).2 (sample_fill g b).2,
   fun h => fits_down h (sample_fill g a).1 (sample_fill g b).1⟩

theorem add_fill (g : NativeGrid) (a b : LocatedUnitCut) (h : Fits a b) :
    Same (add g (fill g a) (fill g b) ((fits_fill g a b).mpr h)) (fill g (sumCut a b h)) := by
  have ha := sample_fill g a
  have hb := sample_fill g b
  exact fsame g ⟨sum_mono _ _ ha.1 hb.1,sum_mono _ _ ha.2 hb.2⟩

universe u v w
variable {S : Type u} {G : Grid S}

/-- The operational labels of the underlying chart and its transported
grid have exactly the same lower memberships on each original point. -/
theorem original_membership (C : MarkedOrder G) (T : NativePresentation C)
    (x : S) (d i : Nat) :
    (sample (gridOf C T) (T.native x)).mem d i ↔ (sourceCut C x).mem d i :=
  ⟨fun ⟨hi,le⟩ => ⟨hi,(T.order _ _).mp le⟩,
   fun ⟨hi,le⟩ => ⟨hi,(T.order _ _).mpr le⟩⟩

private theorem original_observations (C : MarkedOrder G) (T : NativePresentation C) (x : S) :
    SameCut (sample (gridOf C T) (T.native x)) (sourceCut C x) :=
  ⟨fun _ _ _ ub e j mem => ub e j ((original_membership C T x e j).mp mem),
   fun _ _ _ ub e j mem => ub e j ((original_membership C T x e j).mpr mem)⟩

theorem original_product_iff (C : MarkedOrder G) (T : NativePresentation C) (x y z : S) :
    ProductRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔
      Same (T.native z) (multiply (gridOf C T) (T.native x) (T.native y)) := by
  refine Iff.trans ?_ (native_product_iff _ _ _ _)
  have ax := original_observations C T x
  have ay := original_observations C T y
  have az := original_observations C T z
  refine (product_iff _ _ _).trans (Iff.trans ?_ (product_iff _ _ _).symm)
  constructor
  · intro e
    exact ⟨cutLE_trans az.1 (cutLE_trans e.1 (product_mono ax.2 ay.2)),
      cutLE_trans (product_mono ax.1 ay.1) (cutLE_trans e.2 az.2)⟩
  · intro e
    exact ⟨cutLE_trans az.2 (cutLE_trans e.1 (product_mono ax.1 ay.1)),
      cutLE_trans (product_mono ax.2 ay.2) (cutLE_trans e.2 az.1)⟩

theorem original_sum_iff (C : MarkedOrder G) (T : NativePresentation C) (x y z : S) :
    SumRep (sourceCut C x) (sourceCut C y) (sourceCut C z) ↔
      ∃ h, Same (T.native z) (add (gridOf C T) (T.native x) (T.native y) h) := by
  refine Iff.trans ?_ (native_sum_iff _ _ _ _)
  have ax := original_observations C T x
  have ay := original_observations C T y
  have az := original_observations C T z
  refine (sum_iff _ _ _).trans (Iff.trans ?_ (sum_iff _ _ _).symm)
  constructor
  · rintro ⟨fit,e⟩
    have valid := fits_down fit ax.1 ay.1
    exact ⟨valid,cutLE_trans az.1 (cutLE_trans e.1 (sum_mono fit valid ax.2 ay.2)),
      cutLE_trans (sum_mono valid fit ax.1 ay.1) (cutLE_trans e.2 az.2)⟩
  · rintro ⟨fit,e⟩
    have valid := fits_down fit ax.2 ay.2
    exact ⟨valid,cutLE_trans az.2 (cutLE_trans e.1 (sum_mono fit valid ax.1 ay.1)),
      cutLE_trans (sum_mono valid fit ax.2 ay.2) (cutLE_trans e.2 az.1)⟩

/-- The actual conjunctive operation, recovered by the prior tagged
reader determination, has exactly this native real output. No quotient
or positive adherence closure of the original source domain is required. -/
theorem measured_product_iff (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
    (T : NativePresentation C) {E : Type v} {K : Type w} {B : OperationalReadout.Events E}
    {f : S → S → S} (R : OperationalReadout.Raw (K:=K) B G.bottom G.top G.join f)
    (F : Sections C O f) (D : JointReadings R (topology C O)) (x y z : S) :
    Same (T.native z) (multiply (gridOf C T) (T.native x) (T.native y)) ↔ z = f x y :=
  (original_product_iff C T x y z).symm.trans (PresentedJoin.product_iff C O P R F D x y z)

/-- Disjoint union on a witnessed source graph gives the native partial sum. -/
theorem measured_join (C : MarkedOrder G) (O : OrderLaws C) (J : PresentedJoin.LocalLaws C)
    (T : NativePresentation C) {x y z : S} (h : G.join x y z) :
    ∃ fit, Same (T.native z) (add (gridOf C T) (T.native x) (T.native y) fit) :=
  (original_sum_iff C T x y z).mp (PresentedJoin.graph_sum C O J h)

/-- Both directions hold on the stable graph of the very same total
join representative; a positively witnessed original join is handled by
measured_join even when membership is not stable. -/
theorem measured_hull_iff (C : MarkedOrder G) (O : OrderLaws C) (P : PresentedJoin.Presentation C)
    (T : NativePresentation C) (x y z : S) :
    (PresentedJoin.hull C P).join x y z ↔
      ∃ fit, Same (T.native z) (add (gridOf C T) (T.native x) (T.native y) fit) :=
  (OperationalJoin.graph_iff (PresentedJoin.hullOrder C P) (PresentedJoin.hullLaws C O P)
    (PresentedJoin.hullPartial C O P) x y z).trans (original_sum_iff C T x y z)

end Edition.IntervalOperations

#print axioms Edition.IntervalOperations.bracket
#print axioms Edition.IntervalOperations.Control
#print axioms Edition.IntervalOperations.Envelope
#print axioms Edition.IntervalOperations.hull
#print axioms Edition.IntervalOperations.hull_upper
#print axioms Edition.IntervalOperations.productProbe
#print axioms Edition.IntervalOperations.Products
#print axioms Edition.IntervalOperations.product_envelope
#print axioms Edition.IntervalOperations.productCut
#print axioms Edition.IntervalOperations.product_certificate
#print axioms Edition.IntervalOperations.Sums
#print axioms Edition.IntervalOperations.sum_envelope
#print axioms Edition.IntervalOperations.sumCut
#print axioms Edition.IntervalOperations.sum_certificate
#print axioms Edition.IntervalOperations.product_mono
#print axioms Edition.IntervalOperations.sum_mono
#print axioms Edition.IntervalOperations.fits_down
#print axioms Edition.IntervalOperations.product_iff
#print axioms Edition.IntervalOperations.sum_iff
#print axioms Edition.IntervalOperations.sampled_iff
#print axioms Edition.IntervalOperations.multiply
#print axioms Edition.IntervalOperations.add
#print axioms Edition.IntervalOperations.native_product_iff
#print axioms Edition.IntervalOperations.native_sum_iff
#print axioms Edition.IntervalOperations.native_domain_iff
#print axioms Edition.IntervalOperations.multiply_fill
#print axioms Edition.IntervalOperations.fits_fill
#print axioms Edition.IntervalOperations.add_fill
#print axioms Edition.IntervalOperations.original_membership
#print axioms Edition.IntervalOperations.original_product_iff
#print axioms Edition.IntervalOperations.original_sum_iff
#print axioms Edition.IntervalOperations.measured_product_iff
#print axioms Edition.IntervalOperations.measured_join
#print axioms Edition.IntervalOperations.measured_hull_iff
