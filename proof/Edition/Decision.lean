import Edition.Optimization

/-! Expected utility and optional information on explicitly nonempty action menus. -/
set_option genInjectivity false

namespace Edition.Decision

universe u v w t

/-- Binary supremum operations suffice for computing the menu value. -/
structure MaxOrder (V : Type v) where
  le : V → V → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  join : V → V → V
  left : ∀ x y, le x (join x y)
  right : ∀ x y, le y (join x y)
  least : ∀ {x y z}, le x z → le y z → le (join x y) z

def menuValue {A : Type u} {V : Type v} (O : MaxOrder V) (pay : A → V) (head : A) : List A → V
  | [] => pay head
  | a::as => O.join (pay a) (menuValue O pay head as)

theorem leMenu {A : Type u} {V : Type v} (O : MaxOrder V) (pay : A → V) (head : A) (as : List A)
    (a : A) (inside : a ∈ head::as) : O.le (pay a) (menuValue O pay head as) := by
  induction as with
  | nil =>
    cases inside with
    | head => exact O.refl _
    | tail _ h => exact nomatch h
  | cons b bs ih =>
    cases inside with
    | head => exact O.trans (ih (.head _)) (O.right _ _)
    | tail _ h =>
      cases h with
      | head => exact O.left _ _
      | tail _ mem => exact O.trans (ih (.tail _ mem)) (O.right _ _)

theorem menuLeast {A : Type u} {V : Type v} (O : MaxOrder V) (pay : A → V) (head : A) (as : List A)
    (b : V) (upper : ∀ a, a ∈ head::as → O.le (pay a) b) : O.le (menuValue O pay head as) b := by
  induction as with
  | nil => exact upper head (.head _)
  | cons a as ih =>
    apply O.least (upper a (.tail _ (.head _)))
    apply ih
    intro b hb
    cases hb with
    | head => exact upper _ (.head _)
    | tail _ h => exact upper _ (.tail _ (.tail _ h))

/-- A total order gives an actual maximizing menu element inside Prop.
No tie-breaking order or selector is needed for the maximum value. -/
theorem attained {A : Type u} {V : Type v} (O : MaxOrder V)
    (total : ∀ x y, O.le x y ∨ O.le y x) (pay : A → V) (head : A) (as : List A) :
    ∃ a, a ∈ head::as ∧ pay a = menuValue O pay head as := by
  induction as with
  | nil => exact ⟨head,.head _,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,mem,hit⟩ := ih
    rcases total (pay b) (menuValue O pay head bs) with h | h
    · have mem' : a ∈ head::b::bs := by
        cases mem with
        | head => exact .head _
        | tail _ h => exact .tail _ (.tail _ h)
      exact ⟨a,mem',hit.trans (O.antisymm (O.right _ _) (O.least h (O.refl _)))⟩
    · exact ⟨b,.tail _ (.head _),O.antisymm (O.left _ _) (O.least (O.refl _) h)⟩

/-- Relational integral, for example on integrable signal functions. Its
domain is closed under binary pointwise maxima; monotonicity compares
represented integral values. -/
structure SignalIntegral (K : Type w) {V : Type v} (O : MaxOrder V) where
  evaluates : (K → V) → V → Prop
  monotone : ∀ {f g x y}, evaluates f x → evaluates g y → (∀ k, O.le (f k) (g k)) → O.le x y
  admitsJoin : ∀ {f g x y}, evaluates f x → evaluates g y →
    ∃ z, evaluates (fun k => O.join (f k) (g k)) z

theorem integralUnique {K : Type w} {V : Type v} {O : MaxOrder V}
    (I : SignalIntegral K O) {f : K → V} {x y : V} (hx : I.evaluates f x) (hy : I.evaluates f y) :
    x = y := O.antisymm (I.monotone hx hy (fun _ => O.refl _)) (I.monotone hy hx (fun _ => O.refl _))

theorem menuIntegrable {A : Type u} {K : Type w} {V : Type v} {O : MaxOrder V}
    (I : SignalIntegral K O) (conditional : A → K → V) (head : A) (as : List A)
    (each : ∀ a, a ∈ head::as → ∃ x, I.evaluates (conditional a) x) :
    ∃ y, I.evaluates (fun k => menuValue O (fun a => conditional a k) head as) y := by
  induction as with
  | nil => exact each head (.head _)
  | cons b bs ih =>
    obtain ⟨x,hx⟩ := each b (.tail _ (.head _))
    have tail : ∀ a, a ∈ head::bs → ∃ x, I.evaluates (conditional a) x := by
      intro a mem
      cases mem with
      | head => exact each _ (.head _)
      | tail _ m => exact each _ (.tail _ (.tail _ m))
    obtain ⟨y,hy⟩ := ih tail
    exact I.admitsJoin hx hy

/-- The signal and state may be arbitrary types. The tower law calibrates
each action separately. The integral of the conditional maximum exists and
every representation of that integral dominates the actual prior menu value. -/
theorem signalValue {A : Type u} {K : Type w} {X : Type t} {V : Type v} (O : MaxOrder V)
    (I : SignalIntegral K O) (prior : (X → V) → V) (u : A → X → V) (conditional : A → K → V)
    (head : A) (as : List A)
    (tower : ∀ a, a ∈ head::as → I.evaluates (conditional a) (prior (u a))) :
    let after := fun k => menuValue O (fun a => conditional a k) head as
    (∃ y, I.evaluates after y) ∧
    ∀ y, I.evaluates after y → O.le (menuValue O (fun a => prior (u a)) head as) y := by
  refine ⟨menuIntegrable I conditional head as (fun a m => ⟨_,tower a m⟩),?_⟩
  intro y h
  exact menuLeast O _ head as y (fun a mem =>
    I.monotone (tower a mem) h (fun k => leMenu O (fun b => conditional b k) head as a mem))

/-- Fixed-belief counterexample on any state carrier: preserve the same
constant-calibrated expectation functional and reverse the action values. -/
theorem sameBelief {X : Type u} {V : Type v} (O : MaxOrder V) (prior : (X → V) → V)
    (const : ∀ x, prior (fun _ => x) = x) (lo hi : V) (weak : O.le lo hi) (strict : ¬ O.le hi lo) :
    ∃ U W : Bool → X → V,
      (∀ a, O.le (prior (U a)) (prior (U true))) ∧
      (∀ a, O.le (prior (W a)) (prior (W false))) ∧
      (¬ O.le (prior (U true)) (prior (U false))) ∧
      (¬ O.le (prior (W false)) (prior (W true))) := by
  let U := fun (a : Bool) (_ : X) => if a then hi else lo
  let W := fun (a : Bool) (_ : X) => if a then lo else hi
  have ul : prior (U false) = lo := const lo
  have uh : prior (U true) = hi := const hi
  have wl : prior (W true) = lo := const lo
  have wh : prior (W false) = hi := const hi
  refine ⟨U,W,?_,?_,?_,?_⟩
  · intro a
    cases a with
    | false => rw [ul,uh]; exact weak
    | true => exact O.refl _
  · intro a
    cases a with
    | false => exact O.refl _
    | true => rw [wl,wh]; exact weak
  · rw [uh,ul]; exact strict
  · rw [wh,wl]; exact strict

/-- Constructive maximum for the integer numerators in the finite model. -/
def natMaxOrder : MaxOrder Nat where
  le := (· ≤ ·)
  refl := Nat.le_refl
  trans := Nat.le_trans
  antisymm := Nat.le_antisymm
  join a b := if a ≤ b then b else a
  left a b := by split <;> first | assumption | exact Nat.le_refl _
  right a b := by split <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt (Nat.lt_of_not_ge ‹_›)
  least := by intro a b c ac bc; split <;> assumption

open Edition.Optimization

private theorem sumMonotone {X : Type u} (xs : List X) (f g : X → Nat)
    (below : ∀ x, f x ≤ g x) : sumMass xs f ≤ sumMass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (below x) ih

/-- Counting cell totals is the unnormalized outer integral used below. -/
def cellIntegral {K : Type w} (signals : List K) : SignalIntegral K natMaxOrder where
  evaluates f x := sumMass signals f = x
  monotone := by
    intro f g x y hx hy h
    exact hx ▸ hy ▸ sumMonotone signals f g h
  admitsJoin := by intro f g _ _ _ _; exact ⟨_,rfl⟩

def totalWeight {X : Type u} {K : Type w} (signals : List K) (row : K → List X) (weight : X → Nat) : Nat :=
  sumMass signals (fun k => sumMass (row k) weight)

def priorNumerator {X : Type u} {K : Type w} (signals : List K) (row : K → List X)
    (weight payoff : X → Nat) : Nat := sumMass signals (fun k => weightedSum (row k) weight payoff)

def informedNumerator {A : Type t} {X : Type u} {K : Type w}
    (signals : List K) (row : K → List X) (weight : X → Nat) (u : A → X → Nat) (head : A) (as : List A) : Nat :=
  sumMass signals (fun k => menuValue natMaxOrder (fun a => weightedSum (row k) weight (u a)) head as)

/-- Maximize over a common positive denominator. Membership and attainment
are both reported, including when actions tie. -/
theorem commonDenominatorMaximum {A : Type u} (score : A → Nat) (head : A) (as : List A)
    (d : Nat) (positive : 0 < d) :
    let m : Ratio := ⟨menuValue natMaxOrder score head as,d⟩
    m.finite ∧ (∀ a, a ∈ head::as → (Ratio.mk (score a) d).below m) ∧
      ∃ a, a ∈ head::as ∧ Ratio.mk (score a) d = m := by
  obtain ⟨a,member,hit⟩ := attained natMaxOrder Nat.le_total score head as
  exact ⟨positive,fun b inside => Nat.mul_le_mul_right d (leMenu natMaxOrder score head as b inside),
    a,member,congrArg (fun n => Ratio.mk n d) hit⟩

/-- Positive cell probability times the conditional mean, in the same
integer-ratio convention as the finite probability and entropy calculation. -/
theorem signalContribution (total mass value : Nat) (ht : 0 < total) (hm : 0 < mass) :
    let pk : Ratio := ⟨mass,total⟩
    let conditional : Ratio := ⟨value,mass⟩
    pk.finite ∧ conditional.finite ∧
      (pk.times conditional).equalValue ⟨value,total⟩ := by
  refine ⟨ht,hm,?_⟩
  change mass*value*total = value*(total*mass)
  rw [Nat.mul_comm mass value,Edition.Arithmetic.mul_assoc,Nat.mul_comm mass total]

/-- A null cell contributes exactly zero for every action, including at the
pointwise maximum. Its conditional ratio needs no chosen value. -/
theorem nullCell {A : Type t} {X : Type u} (row : List X) (weight : X → Nat) (zero : sumMass row weight = 0)
    (u : A → X → Nat) (head : A) (as : List A) :
    (∀ a, weightedSum row weight (u a) = 0) ∧
    menuValue natMaxOrder (fun a => weightedSum row weight (u a)) head as = 0 := by
  have point (a : A) : weightedSum row weight (u a) = 0 := by
    induction row with
    | nil => rfl
    | cons x xs ih =>
      change weight x + sumMass xs weight = 0 at zero
      have hx : weight x = 0 := Nat.eq_zero_of_le_zero (zero ▸ Nat.le_add_right _ _)
      have hs : sumMass xs weight = 0 := Nat.eq_zero_of_le_zero (zero ▸ Nat.le_add_left _ _)
      change weight x * u a x + weightedSum xs weight (u a) = 0
      rw [hx,Nat.zero_mul,ih hs]
  refine ⟨point,Nat.eq_zero_of_le_zero (menuLeast natMaxOrder _ head as 0 ?_)⟩
  intro a _
  exact (point a).symm ▸ Nat.le_refl 0

/-- An arbitrary finite table of signal cells with arbitrary nonnegative
integer atom weights and nonnegative integer utilities. Normalization is by
the same strictly positive total mass before and after the optional signal. -/
theorem partitionValue {A : Type t} {X : Type u} {K : Type w}
    (signals : List K) (row : K → List X) (weight : X → Nat) (u : A → X → Nat) (head : A) (as : List A)
    (positive : 0 < totalWeight signals row weight) :
    let N := totalWeight signals row weight
    let before : Ratio := ⟨menuValue natMaxOrder (fun a => priorNumerator signals row weight (u a)) head as,N⟩
    let after : Ratio := ⟨informedNumerator signals row weight u head as,N⟩
    before.finite ∧ after.finite ∧ before.below after := by
  have comparison := signalValue natMaxOrder (cellIntegral signals) (priorNumerator signals row weight) u
    (fun a k => weightedSum (row k) weight (u a)) head as (fun _ _ => rfl)
  exact ⟨positive,positive,Nat.mul_le_mul_right _ (comparison.2 _ rfl)⟩

/-- Uniform binary state, two revealed singleton cells, reward one for a
correct guess. The normalized optimal values are 1/2 and 2/2. -/
theorem informativeExample :
    let signals := [false,true]
    let row := fun b : Bool => [b]
    let weight := fun _ : Bool => 1
    let u := fun a x : Bool => if a == x then 1 else 0
    totalWeight signals row weight = 2 ∧
    menuValue natMaxOrder (fun a => priorNumerator signals row weight (u a)) false [true] = 1 ∧
    informedNumerator signals row weight u false [true] = 2 := ⟨rfl,rfl,rfl⟩

private theorem natRightDistrib (a b c : Nat) : (a+b)*c = a*c + b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans
    ((congrArg (fun z => z + c*b) (Nat.mul_comm c a)).trans
      (congrArg (fun z => a*c + z) (Nat.mul_comm c b))))

private theorem scaledSum {X : Type u} (xs : List X) (w : X → Nat) (v : Nat) :
    sumMass xs (fun x => w x * v) = sumMass xs w * v := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    exact (congrArg (fun z => w x * v + z) ih).trans (natRightDistrib _ _ _).symm

private theorem sumCongr {X : Type u} (xs : List X) (f g : X → Nat) (e : ∀ x, f x = g x) :
    sumMass xs f = sumMass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact ((congrArg (fun v => v + sumMass xs f) (e x)).trans
      (congrArg (fun v => g x + v) ih))

theorem priorConstant {X : Type u} {K : Type w} (signals : List K) (row : K → List X)
    (weight : X → Nat) (value : Nat) :
    priorNumerator signals row weight (fun _ => value) = totalWeight signals row weight * value :=
  (sumCongr signals _ _ (fun k => scaledSum (row k) weight value)).trans
    (scaledSum signals (fun k => sumMass (row k) weight) value)

/-- A strictly positive finite prior evaluates a constant at its given value
in normalized ratio coordinates. -/
theorem normalizedConstant {X : Type u} {K : Type w} (signals : List K)
    (row : K → List X) (weight : X → Nat) (value : Nat) (pos : 0 < totalWeight signals row weight) :
    let E : Ratio := ⟨priorNumerator signals row weight (fun _ => value),totalWeight signals row weight⟩
    E.finite ∧ E.equalValue ⟨value,1⟩ := by
  refine ⟨pos,?_⟩
  change priorNumerator signals row weight (fun _ => value) * 1 = value * totalWeight signals row weight
  rw [Nat.mul_one,priorConstant,Nat.mul_comm]

/-- An actual finite policy can be computed when comparisons of its scores
are decidable. A tie keeps the winner from the recursive tail. -/
def integerWinner {A : Type t} (score : A → Nat) (head : A) : List A → A
  | [] => head
  | b::bs =>
    let old := integerWinner score head bs
    if score b ≤ score old then old else b

theorem integerWinner_spec {A : Type t} (score : A → Nat) (head : A) (as : List A) :
    integerWinner score head as ∈ head::as ∧
    score (integerWinner score head as) = menuValue natMaxOrder score head as := by
  induction as with
  | nil => exact ⟨.head _,rfl⟩
  | cons b bs ih =>
    let old := integerWinner score head bs
    have lift (x : A) (inTail : x ∈ head::bs) : x ∈ head::b::bs := by
      cases inTail with
      | head => exact .head _
      | tail _ m => exact .tail _ (.tail _ m)
    have mem : old ∈ head::b::bs := lift old ih.1
    change (if score b ≤ score old then old else b) ∈ head::b::bs ∧
      score (if score b ≤ score old then old else b) = (if score b ≤ menuValue natMaxOrder score head bs
        then menuValue natMaxOrder score head bs else score b)
    have hit : score old = menuValue natMaxOrder score head bs := ih.2
    rw [← hit]
    split <;> first | exact ⟨mem,rfl⟩ | exact ⟨.tail _ (.head _),rfl⟩

/-- The informed numerator is attained by a policy depending only on the
observed cell. Every other menu policy has at most that numerator. -/
theorem partitionPolicy {A : Type t} {X : Type u} {K : Type w} (signals : List K)
    (row : K → List X) (weight : X → Nat) (u : A → X → Nat) (head : A) (as : List A) :
    let value := fun (policy : K → A) => sumMass signals (fun k => weightedSum (row k) weight (u (policy k)))
    (∃ policy : K → A, (∀ k, policy k ∈ head::as) ∧ value policy = informedNumerator signals row weight u head as) ∧
    ∀ policy : K → A, (∀ k, policy k ∈ head::as) → value policy ≤ informedNumerator signals row weight u head as := by
  let score := fun k a => weightedSum (row k) weight (u a)
  refine ⟨⟨fun k => integerWinner (score k) head as,fun k => (integerWinner_spec (score k) head as).1,?_⟩,?_⟩
  · exact sumCongr signals _ _ (fun k => (integerWinner_spec (score k) head as).2)
  · intro policy inside
    exact sumMonotone signals _ _ (fun k => leMenu natMaxOrder (score k) head as (policy k) (inside k))

end Edition.Decision
#print axioms Edition.Decision.MaxOrder
#print axioms Edition.Decision.menuValue
#print axioms Edition.Decision.leMenu
#print axioms Edition.Decision.menuLeast
#print axioms Edition.Decision.attained
#print axioms Edition.Decision.SignalIntegral
#print axioms Edition.Decision.integralUnique
#print axioms Edition.Decision.menuIntegrable
#print axioms Edition.Decision.signalValue
#print axioms Edition.Decision.sameBelief
#print axioms Edition.Decision.natMaxOrder
#print axioms Edition.Decision.cellIntegral
#print axioms Edition.Decision.totalWeight
#print axioms Edition.Decision.priorNumerator
#print axioms Edition.Decision.informedNumerator
#print axioms Edition.Decision.commonDenominatorMaximum
#print axioms Edition.Decision.signalContribution
#print axioms Edition.Decision.nullCell
#print axioms Edition.Decision.partitionValue
#print axioms Edition.Decision.informativeExample
#print axioms Edition.Decision.priorConstant
#print axioms Edition.Decision.normalizedConstant
#print axioms Edition.Decision.integerWinner
#print axioms Edition.Decision.integerWinner_spec
#print axioms Edition.Decision.partitionPolicy
