import Edition.ScalarDetermination
set_option genInjectivity false

namespace Edition.IntervalRealization
open Probability

/-- A rational probe on [0,1], represented without reduction. -/
structure Probe where
  row : Nat
  num : Nat
  valid : num ≤ row+1

def Den (a : Probe) := a.row+1
def LE (a b : Probe) := a.num * Den b ≤ b.num * Den a
def LT (a b : Probe) := a.num * Den b < b.num * Den a
def Principal (a : Probe) := principalCut a.row a.num a.valid
private theorem trans {a b c : Probe} (ab : LE a b) (bc : LE b c) : LE a c :=
  (principalCut_order _ _ _ _ a.valid c.valid).mp (cutLE_trans
    ((principalCut_order _ _ _ _ a.valid b.valid).mpr ab) ((principalCut_order _ _ _ _ b.valid c.valid).mpr bc))
private theorem le_lt {a b c : Probe} (ab : LE a b) (bc : LT b c) : LT a c :=
  Nat.lt_of_not_ge (fun ca => Nat.not_le_of_gt bc (trans ca ab))
private theorem lt_le {a b c : Probe} (ab : LT a b) (bc : LE b c) : LT a c :=
  Nat.lt_of_not_ge (fun ca => Nat.not_le_of_gt ab (trans bc ca))
private theorem dist (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

/-- The mediant is strictly between separated unit probes. -/
theorem interior {a b : Probe} (h : LT a b) : ∃ m, LT a m ∧ LT m b := by
  let d := a.row+(b.row+1)
  have len : d+1 = Den a + Den b := (Nat.succ_add a.row (b.row+1)).symm
  let m : Probe := ⟨d,a.num+b.num,len.symm ▸ Nat.add_le_add a.valid b.valid⟩
  refine ⟨m,?_,?_⟩
  · change a.num*(d+1) < (a.num+b.num)*Den a
    rw [len,Nat.mul_add,dist]
    exact Nat.add_lt_add_left h _
  · change (a.num+b.num)*Den b < b.num*(d+1)
    rw [len,Nat.mul_add,dist]
    exact Nat.add_lt_add_right h _

def Mem (c : LocatedUnitCut) (a : Probe) := c.mem a.row a.num
def UB (c : LocatedUnitCut) (a : Probe) := upperBound c a.row a.num

private theorem ubOfNonmember {c : LocatedUnitCut} {a : Probe} (no : ¬Mem c a) : UB c a := by
  intro d i mem
  exact Nat.le_of_not_gt (fun lt => no (c.lower _ _ _ _ a.valid (Nat.le_of_lt lt) mem))

/-- Relative rounded lower and upper rays. At 0 the lower ray is empty
and at 1 the upper ray is empty. The fields are rational observations. -/
structure Name where
  low : Probe → Prop
  high : Probe → Prop
  down : ∀ {a b}, LE a b → low b → low a
  up : ∀ {a b}, LE a b → high a → high b
  roundedLow : ∀ {a}, low a → ∃ b, LT a b ∧ low b
  roundedHigh : ∀ {b}, high b → ∃ a, LT a b ∧ high a
  disjoint : ∀ {a}, low a → high a → False
  located : ∀ {a b}, LT a b → low a ∨ high b

def NLE (x y : Name) := ∀ a, x.low a → y.low a
def Same (x y : Name) := NLE x y ∧ NLE y x

theorem order_iff_high (x y : Name) : NLE x y ↔ ∀ a, y.high a → x.high a := by
  constructor
  · intro h a ya
    obtain ⟨b,ba,yb⟩ := y.roundedHigh ya
    cases x.located ba with
    | inl xb => exact False.elim (y.disjoint (h b xb) yb)
    | inr xa => exact xa
  · intro h a xa
    obtain ⟨b,ab,xb⟩ := x.roundedLow xa
    cases y.located ab with
    | inl ya => exact ya
    | inr yb => exact False.elim (x.disjoint xb (h b yb))

def realize (c : LocatedUnitCut) : Name where
  low a := ∃ b, LT a b ∧ Mem c b
  high a := ∃ b, LT b a ∧ UB c b
  down h := fun ⟨r,br,mem⟩ => ⟨r,le_lt h br,mem⟩
  up h := fun ⟨r,ra,major⟩ => ⟨r,lt_le ra h,major⟩
  roundedLow := by
    rintro a ⟨b,ab,mem⟩
    obtain ⟨m,am,mb⟩ := interior ab
    exact ⟨m,am,b,mb,mem⟩
  roundedHigh := by
    rintro b ⟨a,ab,major⟩
    obtain ⟨m,am,mb⟩ := interior ab
    exact ⟨m,mb,a,am,major⟩
  disjoint := by
    rintro a ⟨b,ab,mem⟩ ⟨d,da,major⟩
    exact Nat.not_le_of_gt (lt_le da (Nat.le_of_lt ab)) (major _ _ mem)
  located := by
    intro a b ab
    obtain ⟨r,ar,rb⟩ := interior ab
    obtain ⟨s,rs,sb⟩ := interior rb
    cases c.located _ _ _ _ r.valid s.valid rs with
    | inl yes => exact .inl ⟨r,ar,yes⟩
    | inr no => exact .inr ⟨s,sb,ubOfNonmember no⟩

def readCut (x : Name) : LocatedUnitCut where
  mem d i := ∃ hi : i ≤ d+1, ¬ x.high ⟨d,i,hi⟩
  atZero := by
    refine ⟨Nat.zero_le _,?_⟩
    intro bad
    obtain ⟨b,lt,_⟩ := x.roundedHigh bad
    change b.num*1 < 0*Den b at lt
    rw [Nat.zero_mul] at lt
    exact Nat.not_lt_zero _ lt
  bounded := fun ⟨valid,_⟩ => valid
  lower d i e j valid bound := fun ⟨hj,no⟩ => ⟨valid,fun h => no (x.up (a:=⟨d,i,valid⟩) (b:=⟨e,j,hj⟩) bound h)⟩
  located d i e j hi hj sep := by
    cases x.located (a:=⟨d,i,hi⟩) (b:=⟨e,j,hj⟩) sep with
    | inl yes => exact .inl ⟨hi,x.disjoint yes⟩
    | inr yes => exact .inr (fun ⟨_,no⟩ => no yes)

theorem roundtrip_name (x : Name) : Same (realize (readCut x)) x := by
  constructor
  · rintro a ⟨b,ab,_,no⟩
    cases x.located ab with
    | inl ya => exact ya
    | inr yb => exact False.elim (no yb)
  · intro a h
    obtain ⟨b,ab,xb⟩ := x.roundedLow h
    exact ⟨b,ab,b.valid,x.disjoint xb⟩

theorem roundtrip_cut (c : LocatedUnitCut) : SameCut (readCut (realize c)) c := by
  constructor
  · rintro d i hi upper e j ⟨hj,no⟩
    exact Nat.le_of_not_gt (fun gap => no ⟨⟨d,i,hi⟩,gap,upper⟩)
  · intro d i _ upper e j mem
    exact upper e j ⟨c.bounded mem,fun ⟨q,lt,major⟩ => Nat.not_le_of_gt lt (major _ _ mem)⟩

theorem order_realize (a b : LocatedUnitCut) : NLE (realize a) (realize b) ↔ cutLE a b := by
  constructor
  · intro h d i hi ub e j mem
    apply Nat.le_of_not_gt
    intro gap
    let q : Probe := ⟨d,i,hi⟩
    let r : Probe := ⟨e,j,a.bounded mem⟩
    obtain ⟨s,qs,sr⟩ := interior (a:=q) (b:=r) gap
    obtain ⟨k,ks,major⟩ := (order_iff_high _ _).mp h s ⟨q,qs,ub⟩
    exact Nat.not_le_of_gt (lt_le ks (Nat.le_of_lt sr)) (major _ _ mem)
  · intro h
    apply (order_iff_high _ _).mpr
    rintro _ ⟨q,lt,major⟩
    exact ⟨q,lt,h q.row q.num q.valid major⟩


def literal (p : Probe) : Name := realize (Principal p)
theorem literal_low (p a : Probe) : (literal p).low a ↔ LT a p := by
  constructor
  · rintro ⟨r,ar,_,rp⟩
    exact lt_le ar rp
  · intro ap
    obtain ⟨r,ar,rp⟩ := interior ap
    exact ⟨r,ar,r.valid,Nat.le_of_lt rp⟩

theorem literal_high (p a : Probe) : (literal p).high a ↔ LT p a := by
  constructor
  · rintro ⟨r,ra,ub⟩
    exact le_lt (ub p.row p.num ⟨p.valid,Nat.le_refl _⟩ : LE p r) ra
  · intro pa
    obtain ⟨r,pr,ra⟩ := interior pa
    exact ⟨r,ra,fun d i mem => trans (a:=⟨d,i,mem.1⟩) mem.2 (Nat.le_of_lt pr)⟩

def Apart (x y : Name) := ∃ p, x.high p ∧ y.low p

private theorem apartNotReverse {x y : Name} : Apart x y → ¬NLE y x :=
  fun ⟨p,xp,yp⟩ yx => x.disjoint (yx p yp) xp

private theorem apartLE {x y : Name} : Apart x y → NLE x y := by
  rintro ⟨p,xp,yp⟩ q xq
  apply y.down _ yp
  exact Nat.le_of_not_gt (fun gap => x.disjoint xq (x.up (Nat.le_of_lt gap : LE p q) xp))

theorem literal_order (a b : Probe) : NLE (literal a) (literal b) ↔ LE a b :=
  (order_realize _ _).trans (principalCut_order _ _ _ _ a.valid b.valid)

theorem literal_strict (a b : Probe) : Apart (literal a) (literal b) ↔ LT a b := by
  constructor
  · rintro ⟨p,ap,pb⟩
    exact lt_le ((literal_high a p).mp ap) (Nat.le_of_lt ((literal_low b p).mp pb))
  · intro ab
    obtain ⟨p,ap,pb⟩ := interior ab
    exact ⟨p,(literal_high a p).mpr ap,(literal_low b p).mpr pb⟩

def zero : Probe := ⟨0,0,Nat.zero_le _⟩

/-- The published refinement-grid clauses expressed on actual native real
names. Rational relabelings preserve both weak and separated order. -/
structure NativeGrid where
  mark : Probe → Name
  ordered : ∀ a b, NLE (mark a) (mark b) ↔ LE a b
  strict : ∀ a b, LT a b → Apart (mark a) (mark b)
  least : ∀ x, NLE (mark zero) x
  between : ∀ {x y}, Apart x y → ∃ q, Apart x (mark q) ∧ Apart (mark q) y

/-- The ordinary rational grid in the rounded interval itself. -/
def ordinary : NativeGrid where
  mark := literal
  ordered := literal_order
  strict := fun a b => (literal_strict a b).mpr
  least := by
    intro x a h
    have bad := (literal_low zero a).mp h
    change a.num*1 < 0*Den a at bad
    rw [Nat.zero_mul] at bad
    exact False.elim (Nat.not_lt_zero _ bad)
  between := by
    rintro x y ⟨p,xp,yp⟩
    obtain ⟨l,lp,xl⟩ := x.roundedHigh xp
    obtain ⟨r,pr,yr⟩ := y.roundedLow yp
    exact ⟨p,⟨l,xl,(literal_low p l).mpr lp⟩,⟨r,(literal_high p r).mpr pr,yr⟩⟩

private theorem sandwich (g : NativeGrid) {p q : Probe} (h : LT p q) :
    ∃ a b, LT a b ∧ (g.mark a).low p ∧ (g.mark b).high q := by
  obtain ⟨a,pa,aq⟩ := g.between ((literal_strict _ _).mpr h)
  obtain ⟨b,ab,bq⟩ := g.between aq
  obtain ⟨i,pi,ia⟩ := pa
  obtain ⟨j,bj,jq⟩ := bq
  have cmp : LT a b := Nat.lt_of_not_ge (fun ba => apartNotReverse ab ((g.ordered b a).mpr ba))
  exact ⟨a,b,cmp,(g.mark a).down (Nat.le_of_lt ((literal_high p i).mp pi)) ia,
    (g.mark b).up (Nat.le_of_lt ((literal_low q j).mp jq)) bj⟩

/-- The point on the native interval represented by arbitrary visible grid
coordinates. Its rays are unions of rays of lower and upper marked bounds. -/
def fill (g : NativeGrid) (c : LocatedUnitCut) : Name where
  low p := ∃ a, Mem c a ∧ (g.mark a).low p
  high q := ∃ b, UB c b ∧ (g.mark b).high q
  down le := fun ⟨a,ha,l⟩ => ⟨a,ha,(g.mark a).down le l⟩
  up le := fun ⟨b,hb,r⟩ => ⟨b,hb,(g.mark b).up le r⟩
  roundedLow := by
    rintro p ⟨a,mem,h⟩
    obtain ⟨q,pq,l⟩ := (g.mark a).roundedLow h
    exact ⟨q,pq,a,mem,l⟩
  roundedHigh := by
    rintro q ⟨b,ub,h⟩
    obtain ⟨p,pq,r⟩ := (g.mark b).roundedHigh h
    exact ⟨p,pq,b,ub,r⟩
  disjoint := by
    rintro p ⟨a,mem,l⟩ ⟨b,ub,r⟩
    exact (g.mark b).disjoint (((g.ordered a b).mpr (ub _ _ mem)) p l) r
  located := by
    intro p q pq
    obtain ⟨a,b,ab,al,br⟩ := sandwich g pq
    cases c.located _ _ _ _ a.valid b.valid ab with
    | inl mem => exact .inl ⟨a,mem,al⟩
    | inr no => exact .inr ⟨b,ubOfNonmember no,br⟩

/-- A proved least upper bound of the actual marks, not a completeness hypothesis. -/
theorem fill_lub (g : NativeGrid) (c : LocatedUnitCut) (y : Name) :
    NLE (fill g c) y ↔ ∀ a, Mem c a → NLE (g.mark a) y :=
  ⟨fun h a m p l => h p ⟨a,m,l⟩,fun all p ⟨a,m,l⟩ => all a m p l⟩

private theorem locateAt (g : NativeGrid) (x : Name) {a b} (ab : LT a b) :
    NLE (g.mark a) x ∨ ¬NLE (g.mark b) x := by
  obtain ⟨p,ah,bl⟩ := g.strict a b ab
  obtain ⟨q,qp,aq⟩ := (g.mark a).roundedHigh ah
  cases x.located qp with
  | inl l => exact .inl (apartLE ⟨q,aq,l⟩)
  | inr r => exact .inr (fun bx => x.disjoint (bx _ bl) r)

/-- Read an arbitrary native point on the visible grid. -/
def sample (g : NativeGrid) (x : Name) : LocatedUnitCut where
  mem d i := ∃ hi : i ≤ d+1, NLE (g.mark ⟨d,i,hi⟩) x
  atZero := ⟨Nat.zero_le _,g.least x⟩
  bounded := fun ⟨h,_⟩ => h
  lower d i e j hi bound := fun ⟨hj,h⟩ => ⟨hi,fun p l =>
    h p (((g.ordered ⟨d,i,hi⟩ ⟨e,j,hj⟩).mpr bound) p l)⟩
  located d i e j hi hj ab := by
    cases locateAt g x (a:=⟨d,i,hi⟩) (b:=⟨e,j,hj⟩) ab with
    | inl yes => exact .inl ⟨hi,yes⟩
    | inr no => exact .inr (fun ⟨_,h⟩ => no h)

theorem sample_fill (g : NativeGrid) (c : LocatedUnitCut) : SameCut (sample g (fill g c)) c := by
  constructor
  · intro d i hi ub e j mem
    obtain ⟨hj,le⟩ := mem
    let a : Probe := ⟨e,j,hj⟩
    let b : Probe := ⟨d,i,hi⟩
    have below : NLE (fill g c) (g.mark b) := (fill_lub _ _ _).mpr
      (fun p m => (g.ordered p b).mpr (ub _ _ m))
    exact (g.ordered a b).mp (fun t l => below t (le t l))
  · intro d i _ ub e j mem
    exact ub e j ⟨c.bounded mem,fun t l => ⟨⟨e,j,c.bounded mem⟩,mem,l⟩⟩

theorem fill_sample (g : NativeGrid) (x : Name) : Same (fill g (sample g x)) x := by
  constructor
  · exact (fill_lub _ _ _).mpr (fun _ ⟨_,le⟩ => le)
  · intro p xp
    obtain ⟨q,pq,xq⟩ := x.roundedLow xp
    obtain ⟨r,pr,rq⟩ := interior pq
    have gap : Apart (literal r) x := ⟨q,(literal_high r q).mpr rq,xq⟩
    obtain ⟨a,la,ax⟩ := g.between gap
    exact ⟨a,⟨a.valid,apartLE ax⟩,apartLE la p ((literal_low r p).mpr pr)⟩

/-- The two maps preserve and reflect the observable order. -/
theorem fill_order (g : NativeGrid) (a b : LocatedUnitCut) :
    NLE (fill g a) (fill g b) ↔ cutLE a b := by
  constructor
  · intro order d i hi ub e j mem
    let lo : Probe := ⟨e,j,a.bounded mem⟩
    let up : Probe := ⟨d,i,hi⟩
    have toUp := (fill_lub g b (g.mark up)).mpr (fun p m => (g.ordered _ _).mpr (ub _ _ m))
    exact (g.ordered lo up).mp (fun p l => toUp p (order p ⟨lo,mem,l⟩))
  · intro order
    apply (order_iff_high _ _).mpr
    rintro _ ⟨q,ub,h⟩
    exact ⟨q,order _ _ q.valid ub,h⟩


universe u
variable {S : Type u} {G : Grid S}

/-- Underlying real interval presentation, independent of the operational
grid's labels. Onto is merely pointwise and supplies no inverse function. -/
structure NativePresentation (C : MarkedOrder G) where
  native : S → Name
  order : ∀ x y, NLE (native x) (native y) ↔ C.le x y
  strict : ∀ x y, Apart (native x) (native y) ↔ C.lt x y
  covers : ∀ r : Name, ∃ x : S, Same (native x) r

private theorem apartCongr {x x' y y' : Name} (xx : Same x x') (yy : Same y y') :
    Apart x y → Apart x' y' := fun ⟨r,hr,lr⟩ =>
  ⟨r,(order_iff_high _ _).mp xx.2 r hr,yy.1 r lr⟩

private theorem markedLt (C : MarkedOrder G) {a b : Probe} (ab : LT a b) :
    C.lt (G.mark a.row a.num) (G.mark b.row b.num) := by
  obtain ⟨m,am,mb⟩ := interior ab
  cases C.locate (G.mark a.row a.num) _ _ _ _ m.valid b.valid mb with
  | inr yes => exact yes
  | inl bad => exact False.elim (Nat.not_le_of_gt am ((C.markedOrder _ _ _ _ m.valid a.valid).mp bad))

/-- The existing calibration grid interpreted in the underlying native chart.
All grid laws are proved from the original marked interval and chart fields. -/
def gridOf (C : MarkedOrder G) (T : NativePresentation C) : NativeGrid where
  mark a := T.native (G.mark a.row a.num)
  ordered a b := (T.order _ _).trans (C.markedOrder _ _ _ _ a.valid b.valid)
  strict _ _ ab := (T.strict _ _).mpr (markedLt C ab)
  least := by
    intro y
    obtain ⟨v,vy⟩ := T.covers y
    have base := (T.order G.bottom v).mpr (C.bottom_le v)
    exact fun p l => vy.1 p (base p (G.first 0 ▸ l))
  between := by
    intro x y apart
    obtain ⟨a,ax⟩ := T.covers x
    obtain ⟨b,by'⟩ := T.covers y
    have separated := (T.strict a b).mp (apartCongr ⟨ax.2,ax.1⟩ ⟨by'.2,by'.1⟩ apart)
    obtain ⟨d,i,valid,left,right⟩ := C.between separated
    let m := T.native (G.mark d i)
    have refl : Same m m := ⟨fun _ h => h, fun _ h => h⟩
    exact ⟨⟨d,i,valid⟩,apartCongr ax refl ((T.strict _ _).mpr left),
      apartCongr refl by' ((T.strict _ _).mpr right)⟩

/-- Exact local comparison. The underlying native value of a source
preimage must be the constructed grid filling, and conversely. -/
theorem original_iff (C : MarkedOrder G) (T : NativePresentation C) (c : LocatedUnitCut) (x : S) :
    MarkLUB C c x ↔ Same (T.native x) (fill (gridOf C T) c) := by
  let g := gridOf C T
  constructor
  · intro lub
    obtain ⟨w,rep⟩ := T.covers (fill g c)
    have xw : C.le x w := (lub w).mpr (fun d i mem =>
      (T.order _ _).mp (fun p l => rep.2 p ⟨⟨d,i,c.bounded mem⟩,mem,l⟩))
    refine ⟨fun p l => rep.1 p ((T.order _ _).mpr xw p l), ?_⟩
    apply (fill_lub g c _).mpr
    intro a mem
    exact (T.order _ _).mpr ((lub x).mp (C.refl x) a.row a.num mem)
  · intro rep y
    constructor
    · intro xy d i mem
      exact (T.order _ _).mp (fun p l => (T.order _ _).mpr xy p
        (rep.2 p ⟨⟨d,i,c.bounded mem⟩,mem,l⟩))
    · intro all
      have fillBound := (fill_lub g c (T.native y)).mpr (fun a mem =>
        (T.order _ _).mpr (all a.row a.num mem))
      exact (T.order _ _).mp (fun p l => fillBound p (rep.1 p l))

/-- Pointwise onto on the original source when its underlying interval
is natively presented. The inherited P94 preimage theorem receives a
proved LUB of the operationally marked set. -/
theorem original_preimage (C : MarkedOrder G) (T : NativePresentation C) (c : LocatedUnitCut) :
    ∃ x : S, SameCut (sourceCut C x) c ∧ ∀ y, SameCut (sourceCut C y) c → y=x := by
  obtain ⟨x,rep⟩ := T.covers (fill (gridOf C T) c)
  exact determinedPreimage C c ⟨x,(original_iff C T c x).mpr rep⟩

def one : Probe := ⟨0,1,Nat.le_refl _⟩

private theorem lessOne (p : Probe) : LT p one ↔ p.num < Den p := by
  change p.num*1 < 1*Den p ↔ _
  rw [Nat.mul_one,Nat.one_mul]

/-- A second valid name of the top value omits the endpoint itself. -/
def openTop : LocatedUnitCut where
  mem d i := i < d+1
  atZero := Nat.zero_lt_succ 0
  bounded := fun h => Nat.le_of_lt h
  lower d i e j hi le mem :=
    (lessOne ⟨d,i,hi⟩).mp (le_lt (b:=⟨e,j,Nat.le_of_lt mem⟩) le ((lessOne ⟨e,j,Nat.le_of_lt mem⟩).mpr mem))
  located d i e j hi hj sep := .inl ((lessOne ⟨d,i,hi⟩).mp (lt_le (b:=⟨e,j,hj⟩) sep (by
    change j*1 ≤ 1*(e+1)
    rw [Nat.mul_one,Nat.one_mul]
    exact hj : LE ⟨e,j,hj⟩ one)))

/-- Observable equality of the inherited one-sided cuts cannot be replaced
even classically by literal equality of their input records. -/
theorem same_top_distinct : SameCut openTop (Principal one) ∧ openTop ≠ Principal one := by
  have member (a : Probe) : Mem (Principal one) a :=
    ⟨a.valid,by change a.num*1 ≤ 1*Den a; rw [Nat.mul_one,Nat.one_mul]; exact a.valid⟩
  constructor
  · constructor
    · intro d i _ upper e j mem
      exact upper _ _ (member ⟨e,j,Nat.le_of_lt mem⟩)
    · intro d i hi ub e j mem
      let p : Probe := ⟨d,i,hi⟩
      let q : Probe := ⟨e,j,mem.1⟩
      apply Nat.le_of_not_gt
      intro gap
      obtain ⟨s,ps,sq⟩ := interior (a:=p) (b:=q) gap
      have so := lt_le sq (member q).2
      exact Nat.not_le_of_gt ps (ub s.row s.num ((lessOne s).mp so))
  · intro eqv
    have m : (Principal one).mem 0 1 := member one
    have bad : openTop.mem 0 1 := eqv.symm ▸ m
    exact Nat.lt_irrefl 1 bad

end Edition.IntervalRealization

#print axioms Edition.IntervalRealization.Probe
#print axioms Edition.IntervalRealization.Den
#print axioms Edition.IntervalRealization.LE
#print axioms Edition.IntervalRealization.LT
#print axioms Edition.IntervalRealization.Principal
#print axioms Edition.IntervalRealization.interior
#print axioms Edition.IntervalRealization.Mem
#print axioms Edition.IntervalRealization.UB
#print axioms Edition.IntervalRealization.Name
#print axioms Edition.IntervalRealization.NLE
#print axioms Edition.IntervalRealization.Same
#print axioms Edition.IntervalRealization.order_iff_high
#print axioms Edition.IntervalRealization.realize
#print axioms Edition.IntervalRealization.readCut
#print axioms Edition.IntervalRealization.roundtrip_name
#print axioms Edition.IntervalRealization.roundtrip_cut
#print axioms Edition.IntervalRealization.order_realize
#print axioms Edition.IntervalRealization.literal
#print axioms Edition.IntervalRealization.literal_low
#print axioms Edition.IntervalRealization.literal_high
#print axioms Edition.IntervalRealization.Apart
#print axioms Edition.IntervalRealization.literal_order
#print axioms Edition.IntervalRealization.literal_strict
#print axioms Edition.IntervalRealization.zero
#print axioms Edition.IntervalRealization.NativeGrid
#print axioms Edition.IntervalRealization.ordinary
#print axioms Edition.IntervalRealization.fill
#print axioms Edition.IntervalRealization.fill_lub
#print axioms Edition.IntervalRealization.sample
#print axioms Edition.IntervalRealization.sample_fill
#print axioms Edition.IntervalRealization.fill_sample
#print axioms Edition.IntervalRealization.fill_order
#print axioms Edition.IntervalRealization.NativePresentation
#print axioms Edition.IntervalRealization.gridOf
#print axioms Edition.IntervalRealization.original_iff
#print axioms Edition.IntervalRealization.original_preimage
#print axioms Edition.IntervalRealization.one
#print axioms Edition.IntervalRealization.openTop
#print axioms Edition.IntervalRealization.same_top_distinct
