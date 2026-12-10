import Edition.FiniteBayes

set_option genInjectivity false

namespace Edition.Coherence

open Edition.Channel
open Edition.FiniteBayes
universe u v
variable {W : Type u} [Weights W] {X : Type v}

private theorem zeroRight (x : W) : x+0=x := (Weights.addComm _ _).trans (Weights.zeroAdd _)
private theorem mulOne (x : W) : x*1=x := (Weights.mulComm _ _).trans (Weights.oneMul _)
private theorem swapAdd (a b c : W) : a+(b+c)=b+(a+c) := by
  rw [← Weights.addAssoc, Weights.addComm a b, Weights.addAssoc]

private theorem interchange (a b c d : W) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Weights.addAssoc a b (c+d), swapAdd b c d, ← Weights.addAssoc a c (b+d)]

private theorem strictRight (c : W) {x y : W} (h : x<y) : x+c<y+c := by
  rw [Weights.addComm x c,Weights.addComm y c]
  exact Weights.addStrict c h

private theorem sumMap (xs : List X) (f g : X → W) (h : ∀ x, x ∈ xs → f x=g x) :
    total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change f a+total as f=g a+total as g
    rw [h a (.head _),ih (fun x m => h x (.tail _ m))]

private theorem sumZero (xs : List X) : total xs (fun _ => (0:W))=0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact (Weights.zeroAdd _).trans ih

private theorem sumAdd (xs : List X) (f g : X → W) :
    total xs (fun i => f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => exact (Weights.zeroAdd _).symm
  | cons a as ih =>
    exact (congrArg (fun t => (f a+g a)+t) ih).trans (interchange _ _ _ _)

/-- A signed cash amount is received cash less paid cash. Both coordinates
are nonnegative amounts in the common settlement unit. -/
structure Amount (W : Type u) where
  received : W
  paid : W

namespace Amount

def add (a b : Amount W) : Amount W := ⟨a.received+b.received,a.paid+b.paid⟩
def reverse (a : Amount W) : Amount W := ⟨a.paid,a.received⟩
def ticket (payout price : Amount W) : Amount W := add payout (reverse price)
def EqualValue (a b : Amount W) : Prop := a.received+b.paid=b.received+a.paid
def Below (a b : Amount W) : Prop := a.received+b.paid<b.received+a.paid
def Profitable (a : Amount W) : Prop := a.paid<a.received

omit [Weights W] in
private theorem extFields {a b : Amount W} (r : a.received=b.received) (p : a.paid=b.paid) : a=b := by
  cases a; cases b; cases r; cases p; rfl

theorem ticket_add (x y p q : Amount W) :
    ticket (add x y) (add p q)=add (ticket x p) (ticket y q) :=
  extFields (interchange _ _ _ _) (interchange _ _ _ _)

end Amount

inductive Side | buy | sell

def Side.apply : Side → Amount W → Amount W
  | .buy, a => a
  | .sell, a => a.reverse

def unitTicket (unit : W) (wins : Bool) : Amount W := ⟨if wins then unit else 0,0⟩

def portfolio (xs : List X) (quantity : X → Side) (payout price : X → Amount W) : Amount W :=
  ⟨total xs (fun i => ((quantity i).apply ((payout i).ticket (price i))).received),
   total xs (fun i => ((quantity i).apply ((payout i).ticket (price i))).paid)⟩

private theorem uniqueWinner [DecidableEq X] (xs : List X) (distinct : xs.Nodup)
    (state : X) (mem : state ∈ xs) (unit : W) :
    total xs (fun i => if state=i then unit else 0)=unit := by
  induction xs with
  | nil => cases mem
  | cons i is ih =>
    cases distinct with
    | cons fresh dist =>
      by_cases e : state=i
      · change (if state=i then unit else 0)+total is _=unit
        rw [ite_eq_left e]
        have z := sumMap is (fun j => if state=j then unit else 0) (fun _ => 0)
          (fun j m => ite_eq_right (fun h => fresh j m (e.symm.trans h)))
        rw [z,sumZero,zeroRight]
      · change (if state=i then unit else 0)+total is _=unit
        rw [ite_eq_right e,Weights.zeroAdd]
        apply ih dist
        cases mem with
        | head => exact (e rfl).elim
        | tail _ m => exact m

/-- One ticket on every partition cell, all bought or all sold. The finite
enumeration lists *all* possible states and cannot count a winner twice. -/
theorem dutch_partition [DecidableEq X] (states : List X) (distinct : states.Nodup)
    (cover : ∀ state, state ∈ states) (unit : W) (_hu : 0 < unit) (price : X → Amount W)
    (bad : total states (fun i => (price i).received) ≠ unit+total states (fun i => (price i).paid)) :
    ∃ side : Side, ∀ state, Amount.Profitable (portfolio states (fun _ => side)
      (fun i => unitTicket unit (decide (state=i))) price) := by
  let R := total states (fun i => (price i).received)
  let P := total states (fun i => (price i).paid)
  have long (state : X) : (portfolio states (fun _ => .buy)
      (fun i => unitTicket unit (decide (state=i))) price).received=unit+P := by
    change total states (fun i => (if decide (state=i)=true then unit else 0)+(price i).paid)=_
    have paying (i : X) : (if decide (state=i)=true then unit else 0)=(if state=i then unit else 0) := by
      by_cases e : state=i
      · rw [ite_eq_left e,decide_eq_true e]; rfl
      · rw [ite_eq_right e,decide_eq_false e]; rfl
    rw [sumAdd]
    exact congrArg (· + P) ((sumMap states _ _ (fun i _ => paying i)).trans
      (uniqueWinner states distinct state (cover state) unit))
  have cost (state : X) : (portfolio states (fun _ => .buy)
      (fun i => unitTicket unit (decide (state=i))) price).paid=R :=
    sumMap states _ _ (fun i _ => Weights.zeroAdd (price i).received)
  rcases Weights.trichotomy R (unit+P) with under | equal | over
  · refine ⟨.buy,fun state => ?_⟩
    change (portfolio _ (fun _ => .buy) _ _).paid < (portfolio _ (fun _ => .buy) _ _).received
    rw [long,cost]
    exact under
  · exact (bad equal).elim
  · refine ⟨.sell,fun state => ?_⟩
    change (portfolio states (fun _ => .buy) (fun i => unitTicket unit (decide (state=i))) price).received <
      (portfolio states (fun _ => .buy) (fun i => unitTicket unit (decide (state=i))) price).paid
    rw [long,cost]
    exact over

def spread (x y p q : Amount W) : Amount W := (x.ticket p).add (y.ticket q).reverse

private theorem spread_buy {x y p q : Amount W} (same : x.EqualValue y) (cheaper : p.Below q) :
    (spread x y p q).Profitable := by
  change (x.paid+p.received)+(y.received+q.paid)<(x.received+p.paid)+(y.paid+q.received)
  rw [interchange x.paid p.received y.received q.paid,interchange x.received p.paid y.paid q.received,
    Weights.addComm x.paid y.received, show x.received+y.paid=y.received+x.paid from same,
    Weights.addComm p.paid q.received]
  exact Weights.addStrict _ cheaper

theorem dutch_replication (x y : X → Amount W) (same : ∀ w, (x w).EqualValue (y w)) (p q : Amount W)
    (bad : ¬p.EqualValue q) :
    ∃ side : Side, ∀ w, (side.apply (spread (x w) (y w) p q)).Profitable := by
  rcases Weights.trichotomy (p.received+q.paid) (q.received+p.paid) with under | equal | over
  · exact ⟨.buy,fun w => spread_buy (same w) under⟩
  · exact (bad equal).elim
  · refine ⟨.sell,fun w => ?_⟩
    have h := spread_buy ((same w).symm : (y w).EqualValue (x w)) over
    change ((y w).paid+q.received)+((x w).received+p.paid) <
      ((y w).received+q.paid)+((x w).paid+p.received) at h
    change ((x w).received+p.paid)+((y w).paid+q.received) <
      ((x w).paid+p.received)+((y w).received+q.paid)
    rw [Weights.addComm ((x w).received+p.paid),Weights.addComm ((x w).paid+p.received)]
    exact h

/-- The equal payoff for a disjoint union is calculated from actual indicator
tickets; the two component tickets can be traded at their own prices. -/
theorem dutch_disjoint (e f : X → Bool) (disjoint : ∀ w, e w=true → f w=true → False)
    (unit : W) (p q unionPrice : Amount W) (bad : ¬ (p.add q).EqualValue unionPrice) :
    ∃ side : Side, ∀ w, (side.apply
      ((((unitTicket unit (e w)).ticket p).add ((unitTicket unit (f w)).ticket q)).add
        (((unitTicket unit (e w || f w)).ticket unionPrice).reverse))).Profitable := by
  have eqPay (w : X) : ((unitTicket unit (e w)).add (unitTicket unit (f w))).EqualValue
      (unitTicket unit (e w || f w)) := by
    cases he : e w <;> cases hf : f w
    · change ((0:W)+0)+0=0+(0+0)
      rw [Weights.zeroAdd,Weights.zeroAdd]
    · change (0+unit)+0=unit+(0+0)
      rw [Weights.zeroAdd,Weights.zeroAdd]
    · change (unit+0)+0=unit+(0+0)
      rw [zeroRight,Weights.zeroAdd]
    · exact (disjoint w he hf).elim
  obtain ⟨side,profit⟩ := dutch_replication _ _ eqPay _ _ bad
  refine ⟨side,fun w => ?_⟩
  have h := profit w
  unfold spread at h
  rw [Amount.ticket_add] at h
  exact h

/-- A ticket with payout in the interval from zero to the unit is tradable
against any signed price. The two coordinates encode positive and negative
prices without a truncated subtraction. -/
theorem dutch_improper (payout : X → W) (unit : W) (cap : ∀ w, payout w=unit ∨ payout w<unit)
    (price : Amount W) (bad : price.received<price.paid ∨ unit+price.paid<price.received) :
    ∃ side : Side, ∀ w, (side.apply ((⟨payout w,0⟩ : Amount W).ticket price)).Profitable := by
  rcases bad with below | above
  · refine ⟨.buy,fun w => ?_⟩
    change 0+price.received < payout w+price.paid
    rw [Weights.zeroAdd]
    rcases Weights.zeroOrPositive (payout w) with z | pos
    · rw [z,Weights.zeroAdd]; exact below
    · have gain := strictRight price.paid pos
      rw [Weights.zeroAdd] at gain
      exact Weights.trans below gain
  · refine ⟨.sell,fun w => ?_⟩
    change payout w+price.paid < 0+price.received
    rw [Weights.zeroAdd]
    rcases cap w with e | h
    · rw [e]; exact above
    · exact Weights.trans (strictRight price.paid h) above

private theorem positiveLeft {a : W} (ha : 0 < a) (b : W) : 0 < a+b := by
  rcases Weights.zeroOrPositive b with z | hb
  · rw [z,zeroRight]; exact ha
  · have h := Weights.addStrict a hb
    rw [zeroRight] at h
    exact Weights.trans ha h

private theorem zeroParts {a b : W} (h : a+b=0) : a=0 ∧ b=0 := by
  constructor
  · rcases Weights.zeroOrPositive a with z | pos
    · exact z
    · exact (Weights.irrefl _ (h ▸ positiveLeft pos b)).elim
  · rcases Weights.zeroOrPositive b with z | pos
    · exact z
    · exact (Weights.irrefl _ (((Weights.addComm b a).trans h) ▸ positiveLeft pos a)).elim

private theorem zeroMember (xs : List X) (f : X → W) (h : total xs f=0) (x : X) (hx : x ∈ xs) :
    f x=0 := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    have pair := zeroParts h
    cases hx with
    | head => exact pair.1
    | tail _ h => exact ih pair.2 h

private theorem splitMass (p : Law X W) (e : X → Bool) :
    eventMass p e + eventMass p (fun x => !(e x))=p.scale := by
  change total p.support _+total p.support _=p.scale
  rw [← sumAdd]
  apply Eq.trans _ p.normalized
  apply sumMap
  intro x _
  change (if e x then p.mass x else 0)+(if !(e x) then p.mass x else 0)=p.mass x
  cases e x
  · exact Weights.zeroAdd (p.mass x)
  · exact zeroRight (p.mass x)

def eventProbability (p : Law X W) (e : X → Bool) : Ratio W :=
  ⟨eventMass p e,p.scale,p.positive⟩

/-- A probability-one event's excluded atoms have zero mass. Points outside
the explicit finite support are covered as well. -/
theorem probability_one_complement (p : Law X W) (e : X → Bool)
    (old : Ratio.Equivalent (eventProbability p e) ⟨1,1,Weights.zeroOne⟩) :
    eventMass p (fun x => !(e x))=0 ∧ ∀ x, e x=false → p.mass x=0 := by
  change eventMass p e*1=1*p.scale at old
  rw [mulOne,Weights.oneMul] at old
  have h := splitMass p e
  rw [old] at h
  have complement : eventMass p (fun x => !(e x))=0 := by
    rcases Weights.zeroOrPositive (eventMass p (fun x => !(e x))) with z | pos
    · exact z
    · have bad := Weights.addStrict p.scale pos
      rw [zeroRight,h] at bad
      exact (Weights.irrefl _ bad).elim
  refine ⟨complement,fun x hx => ?_⟩
  rcases p.offSupport x with m | z
  · have atom := zeroMember p.support (fun i => if !(e i) then p.mass i else 0) complement x m
    rw [hx] at atom
    exact atom
  · exact z

theorem restrict_to_old (p : Law X W) (e : X → Bool)
    (old : Ratio.Equivalent (eventProbability p e) ⟨1,1,Weights.zeroOne⟩) (a : X → Bool) :
    eventMass p (meet a e)=eventMass p a := by
  apply sumMap
  intro x _
  unfold meet
  cases ha : a x <;> cases he : e x
  · rfl
  · rfl
  · exact ((probability_one_complement p e old).2 x he).symm
  · rfl

private theorem assocMass (p : Law X W) (a b c : X → Bool) :
    eventMass p (meet a (meet b c))=eventMass p (meet (meet a b) c) := by
  apply sumMap
  intro x _
  unfold meet
  cases a x <;> cases b x <;> cases c x <;> rfl

theorem old_evidence (p : Law X W) (a b m e : X → Bool)
    (old : Ratio.Equivalent (eventProbability p e) ⟨1,1,Weights.zeroOne⟩)
    (ha : 0 < eventMass p a) (hb : 0 < eventMass p b) (hm : 0 < eventMass p m)
    (hbm : 0 < eventMass p (meet b m)) :
    ∃ (hae : 0 < eventMass p (meet a e)) (hbe : 0 < eventMass p (meet b e))
      (hmb : 0 < eventMass p (meet m (meet b e))),
    Ratio.Equivalent (Ratio.odds (conditional p a m hm) (conditional p b m hm) hbm)
      (Ratio.product (Ratio.odds (conditional p m (meet a e) hae) (conditional p m (meet b e) hbe) hmb)
        ⟨eventMass p a,eventMass p b,hb⟩) := by
  have ra := restrict_to_old p e old a
  have rb := restrict_to_old p e old b
  have rma := (assocMass p m a e).trans (restrict_to_old p e old (meet m a))
  have rmb := (assocMass p m b e).trans (restrict_to_old p e old (meet m b))
  have mb : 0 < eventMass p (meet m b) := (eventMass_comm p b m) ▸ hbm
  refine ⟨ra.symm ▸ ha,rb.symm ▸ hb,rmb.symm ▸ mb,?_⟩
  change (eventMass p (meet a m)*eventMass p m) *
    ((eventMass p (meet m (meet b e))*eventMass p (meet a e))*eventMass p b) =
    ((eventMass p (meet m (meet a e))*eventMass p (meet b e))*eventMass p a)*
      (eventMass p (meet b m)*eventMass p m)
  rw [ra,rb,rma,rmb]
  exact finite_event_odds p a b m ha hb hm hbm

/-- The conditional is itself a normalized finite law on the original space. -/
def conditionOn (p : Law X W) (e : X → Bool) (he : 0 < eventMass p e) : Law X W where
  support := p.support
  distinct := p.distinct
  mass := fun x => if e x then p.mass x else 0
  offSupport := by
    intro x
    rcases p.offSupport x with m | z
    · exact Or.inl m
    · right
      cases e x
      · rfl
      · exact z
  scale := eventMass p e
  positive := he
  normalized := rfl

theorem eventConditional_eq (p : Law X W) (a e : X → Bool) (he : 0 < eventMass p e) :
    Ratio.Equivalent (eventProbability (conditionOn p e he) a) (conditional p a e he) := by
  have atom : eventMass (conditionOn p e he) a=eventMass p (meet a e) := by
    apply sumMap
    intro x _
    change (if a x then (if e x then p.mass x else 0) else 0) =
      (if (a x && e x) then p.mass x else 0)
    cases a x <;> cases e x <;> rfl
  change eventMass (conditionOn p e he) a*eventMass p e=eventMass p (meet a e)*eventMass p e
  rw [atom]

structure RationalAmount (W : Type u) [Weights W] where
  received : Ratio W
  paid : Ratio W

private theorem mulSwap (a b c : W) : (a*b)*c=(a*c)*b := by
  rw [Weights.mulAssoc a b c, Weights.mulComm b c, ← Weights.mulAssoc a c b]

private theorem mulFlip (a b c : W) : a*(b*c)=b*(a*c) := by
  rw [← Weights.mulAssoc, Weights.mulComm a b, Weights.mulAssoc]

private theorem dr (a b c : W) : (a+b)*c=a*c+b*c := by
  rw [Weights.mulComm (a+b) c, Weights.distribute, Weights.mulComm c a, Weights.mulComm c b]

private theorem basisPos (xs : List X) (f : X → W) (pos : ∀ x, 0 < f x) : 0 < productOf xs f := by
  induction xs with
  | nil => exact Weights.zeroOne
  | cons x xs ih => exact positiveProduct (pos x) ih

private theorem basisEq [DecidableEq X] (xs : List X) (f : X → W) (x : X) (mem : x ∈ xs) :
    f x*factor xs f x=productOf xs f := by
  induction xs with
  | nil => cases mem
  | cons a as ih =>
    change f x*(if x=a then productOf as f else f a*factor as f x)=f a*productOf as f
    by_cases e : x=a
    · rw [ite_eq_left e,e]
    · rw [ite_eq_right e,mulFlip,ih (by cases mem with
        | head => exact (e rfl).elim
        | tail _ m => exact m)]

private theorem oneCell {n d : W} (a b c : W) (clear : (d*a)*b=c) :
    (n*a)*b*d=n*c := by
  rw [← clear,Weights.mulAssoc n a b,mulSwap n (a*b) d,Weights.mulAssoc n d (a*b),
    Weights.mulAssoc d a b]

/-- Independently presented signed rational quotes have one shared settlement
unit on a finite market, with the original positive and negative parts retained. -/
theorem settle [DecidableEq X] (states : List X) (cover : ∀ x, x ∈ states) (q : X → RationalAmount W) :
    ∃ (d : W) (hd : 0 < d) (price : X → Amount W), ∀ x,
    Ratio.Equivalent (q x).received ⟨(price x).received,d,hd⟩ ∧
    Ratio.Equivalent (q x).paid ⟨(price x).paid,d,hd⟩ := by
  let cell := fun x => (q x).received.den*(q x).paid.den
  let d := productOf states cell
  let k := factor states cell
  let price := fun x => Amount.mk (((q x).received.num*(q x).paid.den)*k x)
    (((q x).paid.num*(q x).received.den)*k x)
  refine ⟨d,basisPos states cell (fun x => positiveProduct (q x).received.denPositive (q x).paid.denPositive),
    price,fun x => ?_⟩
  have eq : ((q x).received.den*(q x).paid.den)*k x=d := basisEq states cell x (cover x)
  have eq' : ((q x).paid.den*(q x).received.den)*k x=d := by
    rw [Weights.mulComm (q x).paid.den]; exact eq
  exact ⟨(oneCell _ _ _ eq).symm,(oneCell _ _ _ eq').symm⟩

private theorem addCommon {r s : Ratio W} {w t d : W} (hd : 0<d)
    (hr : Ratio.Equivalent r ⟨w,d,hd⟩) (hs : Ratio.Equivalent s ⟨t,d,hd⟩) :
    Ratio.Equivalent (ratioAdd r s) ⟨w+t,d,hd⟩ := by
  change (r.num*s.den+s.num*r.den)*d=(w+t)*(r.den*s.den)
  rw [dr,mulSwap r.num s.den d, show r.num*d=w*r.den from hr,
    mulSwap s.num r.den d, show s.num*d=t*s.den from hs, Weights.mulAssoc w,Weights.mulAssoc t,
    Weights.mulComm s.den r.den,dr]

private theorem sumCommon (xs : List X) (f : X → Ratio W) (w : X → W) (d : W) (hd : 0<d)
    (reads : ∀ x, Ratio.Equivalent (f x) ⟨w x,d,hd⟩) :
    Ratio.Equivalent (ratioTotal xs f) ⟨total xs w,d,hd⟩ := by
  induction xs with
  | nil => exact (Weights.zeroMul d).trans (Weights.zeroMul 1).symm
  | cons x xs ih => exact addCommon hd (reads x) ih

/-- The fault is stated on sums of the original arbitrarily presented
fractions. The theorem chooses a common unit, checks each reading, and
exhibits one side of the entire partition book with positive net receipts. -/
theorem rational_dutch_partition [DecidableEq X] (states : List X) (distinct : states.Nodup)
    (cover : ∀ x, x ∈ states) (q : X → RationalAmount W)
    (bad : ¬Ratio.Equivalent (ratioTotal states (fun i => (q i).received))
      (ratioAdd ⟨1,1,Weights.zeroOne⟩ (ratioTotal states (fun i => (q i).paid)))) :
    ∃ (d : W) (hd : 0 < d) (price : X → Amount W),
      (∀ i, Ratio.Equivalent (q i).received ⟨(price i).received,d,hd⟩ ∧
        Ratio.Equivalent (q i).paid ⟨(price i).paid,d,hd⟩) ∧
      ∃ side : Side, ∀ state, Amount.Profitable (portfolio states (fun _ => side)
        (fun i => unitTicket d (decide (state=i))) price) := by
  obtain ⟨d,hd,price,reads⟩ := settle states cover q
  refine ⟨d,hd,price,reads,dutch_partition states distinct cover d hd price (fun eq => bad ?_)⟩
  have p := sumCommon states _ _ d hd (fun i => (reads i).1)
  have n := sumCommon states _ _ d hd (fun i => (reads i).2)
  have one : Ratio.Equivalent (⟨1,1,Weights.zeroOne⟩ : Ratio W) ⟨d,d,hd⟩ := Weights.mulComm 1 d
  rw [eq] at p
  exact Ratio.equivalent_trans p (Ratio.equivalent_symm (addCommon hd one n))

/-- Prices 3/4 and 2/3 settle to nine and eight twelfths. Selling one
of each receives seventeen twelfths and pays twelve twelfths in either state. -/
theorem two_state_return (state : Bool) :
    let out := portfolio [false,true] (fun _ => .sell) (fun i => unitTicket (12:Nat) (decide (state=i)))
      (fun i => (⟨if i then 8 else 9,0⟩ : Amount Nat))
    out.received=17 ∧ out.paid=12 := by
  cases state <;> exact ⟨rfl,rfl⟩

/-- An event valuation can also be supplied directly on the Boolean-valued
events of an arbitrary underlying type. Splitting one event into the two
branches of a Boolean test is ordinary finite additivity. -/
structure EventReading (X : Type v) (W : Type u) [Weights W] where
  mass : (X → Bool) → W
  respects : ∀ a b, (∀ x, a x=b x) → mass a=mass b
  split : ∀ a b, mass a=mass (meet a b)+mass (meet a (fun x => !(b x)))
  totalPositive : 0 < mass (fun _ => true)

def finiteReading (p : Law X W) : EventReading X W where
  mass := eventMass p
  respects := by
    intro a b h
    apply sumMap
    intro x _
    rw [h x]
  split := by
    intro a b
    change total p.support _=total p.support _+total p.support _
    rw [← sumAdd]
    apply sumMap
    intro x _
    change (if a x then p.mass x else 0)=
      (if (a x && b x) then p.mass x else 0)+(if (a x && !(b x)) then p.mass x else 0)
    cases a x <;> cases b x
    · exact (Weights.zeroAdd (0:W)).symm
    · exact (Weights.zeroAdd (0:W)).symm
    · exact (Weights.zeroAdd _).symm
    · exact (zeroRight _).symm
  totalPositive := by
    change 0 < total p.support p.mass
    exact p.normalized.symm ▸ p.positive

namespace EventReading

def probability (m : EventReading X W) (e : X → Bool) : Ratio W :=
  ⟨m.mass e,m.mass (fun _ => true),m.totalPositive⟩

def cond (m : EventReading X W) (a b : X → Bool) (hb : 0 < m.mass b) : Ratio W :=
  ⟨m.mass (meet a b),m.mass b,hb⟩

private theorem comm (m : EventReading X W) (a b : X → Bool) :
    m.mass (meet a b)=m.mass (meet b a) := m.respects _ _ (fun x => by
      unfold meet; cases a x <;> cases b x <;> rfl)

private theorem assoc (m : EventReading X W) (a b c : X → Bool) :
    m.mass (meet a (meet b c))=m.mass (meet (meet a b) c) := m.respects _ _ (fun x => by
      unfold meet; cases a x <;> cases b x <;> cases c x <;> rfl)

/-- Probability one implies that intersecting any event with the old evidence
preserves its mass, even when no enumeration of atoms exists. -/
theorem restriction (m : EventReading X W) (e : X → Bool)
    (old : Ratio.Equivalent (m.probability e) ⟨1,1,Weights.zeroOne⟩) (a : X → Bool) :
    m.mass (meet a e)=m.mass a := by
  let top : X → Bool := fun _ => true
  change m.mass e*1=1*m.mass top at old
  rw [mulOne,Weights.oneMul] at old
  have topMeet (b : X → Bool) : m.mass (meet top b)=m.mass b :=
    m.respects _ _ (fun x => by unfold meet top; cases b x <;> rfl)
  have sp := m.split top e
  rw [topMeet,topMeet,old] at sp
  have outside : m.mass (fun x => !(e x))=0 := by
    rcases Weights.zeroOrPositive (m.mass (fun x => !(e x))) with z | h
    · exact z
    · have bad := Weights.addStrict (m.mass top) h
      rw [zeroRight,← sp] at bad
      exact (Weights.irrefl _ bad).elim
  have part := m.split (fun x => !(e x)) a
  rw [outside] at part
  have negligible := (zeroParts part.symm).1
  have cut := m.split a e
  rw [m.comm a (fun x => !(e x)),negligible,zeroRight] at cut
  exact cut.symm

theorem old_evidence_odds (r : EventReading X W) (a b m e : X → Bool)
    (old : Ratio.Equivalent (r.probability e) ⟨1,1,Weights.zeroOne⟩)
    (ha : 0 < r.mass a) (hb : 0 < r.mass b) (hm : 0 < r.mass m) (hbm : 0 < r.mass (meet b m)) :
    ∃ (hae : 0 < r.mass (meet a e)) (hbe : 0 < r.mass (meet b e))
      (hmb : 0 < r.mass (meet m (meet b e))),
      Ratio.Equivalent (Ratio.odds (r.cond a m hm) (r.cond b m hm) hbm)
        (Ratio.product (Ratio.odds (r.cond m (meet a e) hae) (r.cond m (meet b e) hbe) hmb)
          ⟨r.mass a,r.mass b,hb⟩) := by
  have ra := r.restriction e old a
  have rb := r.restriction e old b
  have rma := (r.assoc m a e).trans ((r.restriction e old (meet m a)).trans (r.comm m a))
  have rmb := (r.assoc m b e).trans ((r.restriction e old (meet m b)).trans (r.comm m b))
  refine ⟨ra.symm ▸ ha,rb.symm ▸ hb,rmb.symm ▸ hbm,?_⟩
  change (r.mass (meet a m)*r.mass m)*((r.mass (meet m (meet b e))*r.mass (meet a e))*r.mass b) =
    ((r.mass (meet m (meet a e))*r.mass (meet b e))*r.mass a)*(r.mass (meet b m)*r.mass m)
  rw [ra,rb,rma,rmb]
  exact event_odds _ _ _ _ _ ha hb hm hbm

end EventReading

#print axioms Amount.ticket_add
#print axioms dutch_partition
#print axioms dutch_replication
#print axioms dutch_disjoint
#print axioms dutch_improper
#print axioms settle
#print axioms rational_dutch_partition
#print axioms two_state_return
#print axioms probability_one_complement
#print axioms restrict_to_old
#print axioms conditionOn
#print axioms eventConditional_eq
#print axioms old_evidence
#print axioms finiteReading
#print axioms EventReading.restriction
#print axioms EventReading.old_evidence_odds

end Edition.Coherence
