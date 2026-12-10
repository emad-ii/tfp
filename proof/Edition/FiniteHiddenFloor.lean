import Init
set_option genInjectivity false

namespace Edition.FiniteHiddenFloor

/-- A scalar interface on the nonnegative cone, independent of any density,
null set, or posterior. No trichotomy, decidable order, or choice operation. -/
class Cone (V : Type u) extends Add V, Mul V, Zero V, One V, LE V where
  addAssoc : ∀ a b c : V, (a+b)+c=a+(b+c)
  addComm : ∀ a b : V, a+b=b+a
  zeroAdd : ∀ a : V, 0+a=a
  mulComm : ∀ a b : V, a*b=b*a
  oneMul : ∀ a : V, 1*a=a
  zeroMul : ∀ a : V, 0*a=0
  distribute : ∀ a b c : V, a*(b+c)=a*b+a*c
  mulMono : ∀ c : V, ∀ {a b : V}, a ≤ b → a*c ≤ b*c
  zeroBelow : ∀ a : V, 0 ≤ a
  antisymm : ∀ {a b : V}, a ≤ b → b ≤ a → a=b
  oneNeZero : (1 : V) ≠ 0
  max : V → V → V
  leMaxLeft : ∀ a b : V, a ≤ max a b
  leMaxRight : ∀ a b : V, b ≤ max a b
  maxSelf : ∀ a : V, max a a = a
  invFloor : (a : V) → 1 ≤ a → V
  mulInvFloor : ∀ (a : V) (h : 1 ≤ a), a * invFloor a h = 1
  gap : V → V → V
  gapAdd : ∀ {a b : V}, a ≤ b → a + gap b a = b
  gapSame : ∀ a : V, gap a a = 0

universe u v w x z
variable {V : Type u} {A : Type v} {S : Type w} {E : Type x} [Cone V]

def total (xs : List A) (f : A → V) : V :=
  match xs with
  | [] => 0
  | a::t => f a + total t f

private theorem sumCongr (xs : List A) (f g : A → V) (eq : ∀ a, f a = g a) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    change f a + total t f = g a + total t g
    exact (congrArg (· + total t f) (eq a)).trans (congrArg (g a + ·) ih)

private theorem sumAdd (xs : List A) (p q : A → V) :
    total xs (fun a => p a + q a) = total xs p + total xs q := by
  induction xs with
  | nil => exact (Cone.zeroAdd _).symm
  | cons a tail ih =>
    change (p a+q a)+total tail _ = (p a+total tail p)+(q a+total tail q)
    rw [ih, Cone.addAssoc, ← Cone.addAssoc (q a), Cone.addComm (q a) (total tail p),
      Cone.addAssoc (total tail p), ← Cone.addAssoc (p a)]

private theorem sumMul (xs : List A) (p : A → V) (c : V) :
    total xs (fun a => p a * c) = total xs p * c := by
  induction xs with
  | nil => exact (Cone.zeroMul c).symm
  | cons a tail ih =>
    change p a*c + total tail _ = (p a+total tail p)*c
    rw [ih, Cone.mulComm (p a) c, Cone.mulComm (total tail p) c,
      Cone.mulComm (p a+total tail p) c]
    exact (Cone.distribute _ _ _).symm

/-- The inverse input has the concrete lower bound one, including on exceptional rows. -/
def cap (a : V) : V := Cone.invFloor (Cone.max 1 a) (Cone.leMaxLeft 1 a)

theorem capIdentity (a : V) : Cone.max 1 a * cap a = 1 :=
  Cone.mulInvFloor _ _

private theorem capBound (a : V) : a * cap a ≤ 1 :=
  capIdentity a ▸ Cone.mulMono (cap a) (Cone.leMaxRight 1 a)

private theorem capOne : cap (1 : V) = 1 :=
  (Cone.oneMul _).symm.trans
    ((congrArg (· * cap 1) (Cone.maxSelf (1 : V)).symm).trans (capIdentity _))

/-- For prescribed prior p, the positive cone maps to the simplex
continuously and identically on already normalized rows. No signal test
or arbitrary null-row selector is performed. -/
def repair (xs : List A) (p f : A → V) (a : A) : V :=
  let mass := total xs f
  let c := cap mass
  f a * c + p a * Cone.gap 1 (mass*c)

theorem repairNormalized (xs : List A) (p f : A → V) (hp : total xs p = 1) :
    total xs (repair xs p f) = 1 := by
  unfold repair
  rw [sumAdd,sumMul,sumMul,hp,Cone.oneMul]
  exact Cone.gapAdd (capBound _)

theorem repairFixes (xs : List A) (p f : A → V) (hf : total xs f = 1) (a : A) :
    repair xs p f a = f a := by
  change f a * cap (total xs f) + p a * Cone.gap 1 (total xs f * cap (total xs f)) = f a
  rw [hf, capOne, Cone.oneMul, Cone.gapSame, Cone.mulComm (p a),
    Cone.zeroMul, Cone.addComm, Cone.zeroAdd, Cone.mulComm _ (1 : V), Cone.oneMul]

/-- The specified signal measure and its scalar integral facts.
Almost-everywhere equality is relative to that same measure. The only
identification fact here is scalar density uniqueness; it is not a
premise asserting existence or uniqueness of any multivariate kernel. -/
structure Signal (S : Type w) (E : Type x) (V : Type u) [Cone V] where
  whole : E
  volume : E → V
  measurable : (S → V) → Prop
  conull : (S → Prop) → Prop
  integral : E → (S → V) → V
  all : ∀ p, (∀ s, p s) → conull p
  weaken : ∀ {p q}, conull p → (∀ s, p s → q s) → conull q
  and : ∀ {p q}, conull p → conull q → conull (fun s => p s ∧ q s)
  measConst : ∀ c, measurable (fun _ => c)
  measAdd : ∀ {f g}, measurable f → measurable g → measurable (fun s => f s + g s)
  measMul : ∀ {f g}, measurable f → measurable g → measurable (fun s => f s * g s)
  measCap : ∀ {f}, measurable f → measurable (fun s => cap (f s))
  measGapOne : ∀ {f}, measurable f → measurable (fun s => Cone.gap 1 (f s))
  integralOne : ∀ e, integral e (fun _ => 1) = volume e
  integralZero : ∀ e, integral e (fun _ => 0) = 0
  integralAdd : ∀ e {f g}, measurable f → measurable g →
    integral e (fun s => f s+g s) = integral e f + integral e g
  integralCongr : ∀ e {f g}, measurable f → measurable g →
    conull (fun s => f s = g s) → integral e f = integral e g
  densityUnique : ∀ {f g}, measurable f → measurable g →
    (∀ e, integral e f = integral e g) → conull (fun s => f s = g s)

namespace Signal
variable (M : Signal S E V)

theorem finiteConull (xs : List A) (p : A → S → Prop)
    (every : ∀ i, conull M (p i)) : conull M (fun s => ∀ i, i ∈ xs → p i s) := by
  induction xs with
  | nil => exact M.all _ (fun _ _ none => nomatch none)
  | cons a xs ih =>
    apply M.weaken (M.and (every a) ih)
    intro s both i included
    cases included with
    | head => exact both.1
    | tail _ mem => exact both.2 i mem

theorem sumMeas (xs : List A) (f : A → S → V) (meas : ∀ i, M.measurable (f i)) :
    M.measurable (fun s => total xs (fun i => f i s)) := by
  induction xs with
  | nil => exact M.measConst 0
  | cons a t ih => exact M.measAdd (meas a) ih

theorem integralSum (xs : List A) (f : A → S → V) (meas : ∀ i, M.measurable (f i)) (e : E) :
    M.integral e (fun s => total xs (fun i => f i s)) = total xs (fun i => M.integral e (f i)) := by
  induction xs with
  | nil => exact M.integralZero e
  | cons a t ih =>
    change M.integral e (fun s => f a s + total t (fun i => f i s)) =
      M.integral e (f a) + total t (fun i => M.integral e (f i))
    exact (M.integralAdd e (meas a) (M.sumMeas t f meas)).trans (congrArg (_ + ·) ih)

theorem repairMeas (xs : List A) (p : A → V) (f : A → S → V)
    (meas : ∀ i, M.measurable (f i)) (i : A) :
    M.measurable (fun s => repair xs p (fun j => f j s) i) :=
  have capped := M.measCap (M.sumMeas xs f meas)
  M.measAdd (M.measMul (meas i) capped)
    (M.measMul (M.measConst (p i))
      (M.measGapOne (M.measMul (M.sumMeas xs f meas) capped)))

/-- A finite-coordinate conditional is a measurable simplex row at every
signal, with each rectangle reproducing the retained joint law. -/
def Conditional (xs : List A) (joint : A → E → V) (q : A → S → V) : Prop :=
  (∀ i, M.measurable (q i)) ∧
  (∀ s, total xs (fun i => q i s) = 1) ∧
  (∀ i e, M.integral e (q i) = joint i e)

/-- Finite-hidden kernel existence from scalar RN data. The sum-to-one
claim is derived on one conull set from the marginal and density
uniqueness. The prior is computed from the whole-event joint masses. -/
theorem finiteHiddenFromRN (xs : List A) (_distinct : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (joint : A → E → V)
    (probability : M.volume M.whole = 1)
    (marginal : ∀ e, total xs (fun i => joint i e) = M.volume e)
    (d : A → S → V) (md : ∀ i, M.measurable (d i))
    (rd : ∀ i e, M.integral e (d i) = joint i e) :
    let q := fun i s => repair xs (fun j => joint j M.whole) (fun j => d j s) i
    M.Conditional xs joint q ∧
    M.conull (fun s => ∀ i, q i s = d i s) ∧
    ∀ rival, M.Conditional xs joint rival →
      M.conull (fun s => ∀ i, rival i s = q i s) := by
  let p := fun j => joint j M.whole
  have hp : total xs p = 1 := (marginal M.whole).trans probability
  let q := fun i s => repair xs p (fun j => d j s) i
  have sums : ∀ e, M.integral e (fun s => total xs (fun i => d i s)) =
      M.integral e (fun _ => 1) := by
    intro e
    calc
      _ = total xs (fun i => M.integral e (d i)) := M.integralSum xs d md e
      _ = total xs (fun i => joint i e) := sumCongr xs _ _ (fun i => rd i e)
      _ = M.volume e := marginal e
      _ = _ := (M.integralOne e).symm
  have good : M.conull (fun s => total xs (fun i => d i s) = 1) :=
    M.densityUnique (M.sumMeas xs d md) (M.measConst 1) sums
  have agree : M.conull (fun s => ∀ i, q i s = d i s) :=
    M.weaken good (fun s g i => repairFixes xs p _ g i)
  have mq : ∀ i, M.measurable (q i) := M.repairMeas xs p d md
  have rq : ∀ i e, M.integral e (q i) = joint i e :=
    fun i e => (M.integralCongr e (mq i) (md i) (M.weaken agree (fun _ a => a i))).trans (rd i e)
  refine ⟨⟨mq,fun s => repairNormalized xs p (fun i => d i s) hp, rq⟩,agree,?_⟩
  intro rival h
  have each : ∀ i, M.conull (fun s => rival i s = q i s) :=
    fun i => M.densityUnique (h.1 i) (mq i) (fun e => (h.2.2 i e).trans (rq i e).symm)
  exact M.weaken (M.finiteConull xs _ each) (fun _ hh i => hh i (cover i))

/-- Exact end-to-end existence test for this remaining analytic interface:
scalar RN availability for every coordinate, packaged coherently, is both
necessary and sufficient. This equivalence does not supply the RN densities. -/
theorem existsConditionalIffRN (xs : List A) (distinct : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (joint : A → E → V) (probability : M.volume M.whole = 1)
    (marginal : ∀ e, total xs (fun i => joint i e) = M.volume e) :
    (∃ q, M.Conditional xs joint q) ↔
      ∃ d : A → S → V, (∀ i, M.measurable (d i)) ∧
        ∀ i e, M.integral e (d i) = joint i e := by
  constructor
  · intro existing
    obtain ⟨q,hq⟩ := existing
    exact ⟨q,hq.1,hq.2.2⟩
  · intro rn
    obtain ⟨d,md,rd⟩ := rn
    exact ⟨_, (M.finiteHiddenFromRN xs distinct cover joint probability marginal d md rd).1⟩

/-- Finite witness assembly stays in Prop. Only equality of the actual
finite hidden labels is decidable (for example labels of type Fin n).
There is no requirement to decide any subset of the signal space. -/
theorem finiteWitnesses {F : Type z} [DecidableEq A] (default : F) (xs : List A)
    (valid : A → F → Prop) (witness : ∀ i, ∃ f, valid i f) :
    ∃ rows : A → F, ∀ i, i ∈ xs → valid i (rows i) := by
  induction xs with
  | nil => exact ⟨fun _ => default,fun _ absent => nomatch absent⟩
  | cons a t ih =>
    obtain ⟨f,hf⟩ := witness a
    obtain ⟨q,hq⟩ := ih
    refine ⟨fun i => if i=a then f else q i,?_⟩
    intro i mem
    by_cases equal : i=a
    · subst i
      change valid a (if a = a then f else q a)
      rw [ite_eq_left rfl]
      exact hf
    · have inTail : i ∈ t := by
        cases mem with
        | head => exact False.elim (equal rfl)
        | tail _ k => exact k
      change valid i (if i = a then f else q i)
      rw [ite_eq_right equal]
      exact hq i inTail

/-- With an actual finite labelling, individual scalar RN existence already
suffices. The finite witness proof supplies the family, the signal retains
its original sigma algebra, and there is no use of a choice axiom. -/
theorem existsConditionalIffCoordinateRN (xs : List A) [DecidableEq A]
    (distinct : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (joint : A → E → V) (probability : M.volume M.whole = 1)
    (marginal : ∀ e, total xs (fun i => joint i e) = M.volume e) :
    (∃ q, M.Conditional xs joint q) ↔
      ∀ i, ∃ f : S → V, M.measurable f ∧ ∀ e, M.integral e f = joint i e := by
  constructor
  · intro ex i
    obtain ⟨q,cert⟩ := ex
    exact ⟨q i,cert.1 i,cert.2.2 i⟩
  · intro each
    obtain ⟨d,hd⟩ := finiteWitnesses (F := S → V) (fun _ : S => (0:V)) xs
      (fun i f => M.measurable f ∧ ∀ e, M.integral e f = joint i e) each
    exact (M.existsConditionalIffRN xs distinct cover joint probability marginal).mpr
      ⟨d,fun i => (hd i (cover i)).1, fun i => (hd i (cover i)).2⟩

/-- The exact fibre: among measurable everywhere normalized rows, the
compatible alternatives are precisely the single common conull class. -/
theorem conditionalIffConull (xs : List A) (cover : ∀ i, i ∈ xs)
    (joint : A → E → V) (q rival : A → S → V) (cert : M.Conditional xs joint q)
    (mr : ∀ i, M.measurable (rival i)) (normalized : ∀ s, total xs (fun i => rival i s) = 1) :
    M.Conditional xs joint rival ↔ M.conull (fun s => ∀ i, rival i s = q i s) := by
  constructor
  · intro compatible
    have each : ∀ i, M.conull (fun s => rival i s = q i s) :=
      fun i => M.densityUnique (mr i) (cert.1 i) (fun e => (compatible.2.2 i e).trans (cert.2.2 i e).symm)
    exact M.weaken (M.finiteConull xs _ each) (fun _ hh i => hh i (cover i))
  · intro same
    exact ⟨mr,normalized,fun i e =>
      (M.integralCongr e (mr i) (cert.1 i) (M.weaken same (fun _ g => g i))).trans (cert.2.2 i e)⟩

/-- Coordinate rectangles are sufficient for every finite hidden event
with section e_i, without assuming common signal sections. -/
theorem sectionReadout (xs : List A) (joint : A → E → V) (q : A → S → V)
    (cert : M.Conditional xs joint q) (sec : A → E) :
    total xs (fun i => M.integral (sec i) (q i)) = total xs (fun i => joint i (sec i)) :=
  sumCongr xs _ _ (fun i => cert.2.2 i (sec i))

end Signal

#print axioms capIdentity
#print axioms repairNormalized
#print axioms repairFixes
#print axioms Signal.finiteHiddenFromRN
#print axioms Signal.existsConditionalIffRN
#print axioms Signal.existsConditionalIffCoordinateRN
#print axioms Signal.conditionalIffConull
#print axioms Signal.sectionReadout

end Edition.FiniteHiddenFloor
