import Edition.Optimization

set_option genInjectivity false

/-! A single retained count mark is evaluated under the two product laws.
Its probability ratio is exactly the existing finite KL code. -/
namespace Edition.MarkedTypeReading
open Edition.Arithmetic Edition.Optimization
universe u
variable {X : Type u}

def listedType (xs : List X) (q : X → Nat) : List X :=
  match xs with
  | [] => []
  | x :: tail => List.replicate (q x) x ++ listedType tail q

def wordWeight (p : X → Nat) : List X → Nat
  | [] => 1
  | x :: tail => p x * wordWeight p tail

private theorem repLen (x : X) (n : Nat) : (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem appLen (a b : List X) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem listedType_length (xs : List X) (q : X → Nat) :
    (listedType xs q).length = sumMass xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (appLen _ _).trans ((congrArg (fun t => t+(listedType xs q).length) (repLen x (q x))).trans
      (congrArg (fun t => q x+t) ih))

private theorem wordWeight_append (p : X → Nat) (a b : List X) :
    wordWeight p (a ++ b) = wordWeight p a * wordWeight p b := by
  induction a with
  | nil => exact (Nat.one_mul _).symm
  | cons x xs ih =>
    exact (congrArg (fun z => p x * z) ih).trans (mul_assoc _ _ _).symm

private theorem wordWeight_replicate (p : X → Nat) (x : X) (n : Nat) :
    wordWeight p (List.replicate n x) = (p x)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p x * wordWeight p (List.replicate n x) = (p x)^n * p x
    exact (congrArg (fun z => p x*z) ih).trans (Nat.mul_comm _ _)

theorem listedType_weight (xs : List X) (q p : X → Nat) :
    wordWeight p (listedType xs q) = weightProduct xs q p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (wordWeight_append p (List.replicate (q x) x) (listedType xs q)).trans
      ((congrArg (fun z => z * wordWeight p (listedType xs q)) (wordWeight_replicate p x (q x))).trans
        (congrArg (fun z => (p x)^(q x)*z) ih))

theorem wordWeight_perm (p : X → Nat) {a b : List X} (h : a.Perm b) :
    wordWeight p a = wordWeight p b := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun z => p x*z) ih
  | swap x y tail =>
    change p y * (p x * wordWeight p tail) = p x * (p y * wordWeight p tail)
    exact (mul_assoc _ _ _).symm.trans
      ((congrArg (fun z => z * wordWeight p tail) (Nat.mul_comm _ _)).trans (mul_assoc _ _ _))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def markNumerator (p : X → Nat) : List (List X) → Nat
  | [] => 0
  | w :: ws => wordWeight p w + markNumerator p ws

theorem markNumerator_eq (xs : List X) (q p : X → Nat) (words : List (List X))
    (sameMark : ∀ w ∈ words, w.Perm (listedType xs q)) :
    markNumerator p words = words.length * weightProduct xs q p := by
  induction words with
  | nil => exact (Nat.zero_mul _).symm
  | cons w ws ih =>
    have hw := (wordWeight_perm p (sameMark w (.head ws))).trans (listedType_weight xs q p)
    have hs := ih (fun v hv => sameMark v (.tail w hv))
    change wordWeight p w + markNumerator p ws = (ws.length+1) * weightProduct xs q p
    exact (congrArg (fun z => z+markNumerator p ws) hw).trans
      ((congrArg (fun z => weightProduct xs q p+z) hs).trans
        ((Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm))

/-- A duplicate-free list of orders is one event. Any nonempty subset
of the listed type suffices, provided the same list is used in both laws. -/
def markReading (xs : List X) (q p : X → Nat) (words : List (List X)) : Ratio :=
  ⟨markNumerator p words, (sumMass xs p)^(sumMass xs q)⟩

def relativeReading (before after : Ratio) : Ratio :=
  ⟨after.numerator * before.denominator, before.numerator * after.denominator⟩

private theorem factor (k a b : Nat) : (k*a)*b = a*(k*b) :=
  (congrArg (fun z => z*b) (Nat.mul_comm k a)).trans (mul_assoc a k b)

/-- The existing exponentiated KL evaluator compares these exact two mark readings. -/
theorem same_mark_code (xs : List X) (q p : X → Nat) (words : List (List X))
    (sameMark : ∀ w ∈ words, w.Perm (listedType xs q))
    (live : 0 < words.length) (hq : 0 < sumMass xs q) (hp : 0 < sumMass xs p)
    (supported : Supported xs q p) :
    let before := markReading xs q p words
    let after := markReading xs q q words
    before.finite ∧ after.finite ∧
      (relativeReading before after).finite ∧
      (relativeReading before after).equalValue (cost xs q p) := by
  have old := markNumerator_eq xs q p words sameMark
  have new := markNumerator_eq xs q q words sameMark
  refine ⟨Nat.pow_pos hp, Nat.pow_pos hq, ?_, ?_⟩
  · change 0 < markNumerator p words * (sumMass xs q)^(sumMass xs q)
    rw [old]
    exact Nat.mul_pos (Nat.mul_pos live ((product_positive_iff xs q p).mpr supported)) (Nat.pow_pos hq)
  · change (markNumerator q words * (sumMass xs p)^(sumMass xs q))*(cost xs q p).denominator =
      (cost xs q p).numerator*(markNumerator p words * (sumMass xs q)^(sumMass xs q))
    rw [old, new]
    let a := weightProduct xs q q
    let b := (sumMass xs p)^(sumMass xs q)
    let c := weightProduct xs q p
    let e := (sumMass xs q)^(sumMass xs q)
    let k := words.length
    change ((k*a)*b)*(c*e) = (a*b)*((k*c)*e)
    rw [mul_assoc k a b, mul_assoc k c e]
    exact (factor k (a*b) (c*e))

/-- The fixed positive after-reading does not erase or add distinctions
between candidate before-readings. It need not identify the whole before-law. -/
theorem before_reading_iff (p r after : Ratio)
    (live : 0 < after.numerator * after.denominator) :
    (relativeReading p after).equalValue (relativeReading r after) ↔ p.equalValue r := by
  change (after.numerator*p.denominator)*(r.numerator*after.denominator) =
    (after.numerator*r.denominator)*(p.numerator*after.denominator) ↔
    p.numerator*r.denominator = r.numerator*p.denominator
  have swap (d a : Nat) : (after.numerator*d)*(a*after.denominator) =
      (after.numerator*after.denominator)*(d*a) :=
    (congrArg (fun z => (after.numerator*d)*z) (Nat.mul_comm a after.denominator)).trans
      (shuffle _ _ _ _)
  constructor
  · intro h
    have hh := Nat.eq_of_mul_eq_mul_left live ((swap p.denominator r.numerator).symm.trans
      (h.trans (swap r.denominator p.numerator)))
    exact (Nat.mul_comm _ _).trans (hh.symm.trans (Nat.mul_comm _ _))
  · intro h
    have hh : p.denominator*r.numerator = r.denominator*p.numerator :=
      (Nat.mul_comm _ _).trans (h.symm.trans (Nat.mul_comm _ _))
    exact (swap p.denominator r.numerator).trans
      ((congrArg (fun z => (after.numerator*after.denominator)*z) hh).trans
        (swap r.denominator p.numerator).symm)

/-- Within the live supported class the mark gives exactly the cost fibre:
two before-laws give the same score iff they agree on the probability of
this event. No identification of all their atom weights is needed. -/
theorem same_mark_determines (xs : List X) (q p r : X → Nat) (words : List (List X))
    (sameMark : ∀ w ∈ words, w.Perm (listedType xs q)) (live : 0 < words.length)
    (hq : 0 < sumMass xs q) :
    (cost xs q p).equalValue (cost xs q r) ↔
      (markReading xs q p words).equalValue (markReading xs q r words) := by
  let n := sumMass xs q
  let a := weightProduct xs q p
  let b := weightProduct xs q r
  let c := (sumMass xs p)^n
  let e := (sumMass xs r)^n
  let g : Ratio := ⟨weightProduct xs q q, n^n⟩
  have gLive : 0 < g.numerator*g.denominator := Nat.mul_pos
    ((product_positive_iff xs q q).mpr (fun _ _ h => h)) (Nat.pow_pos hq)
  have first := before_reading_iff (⟨a,c⟩ : Ratio) ⟨b,e⟩ g gLive
  change (cost xs q p).equalValue (cost xs q r) ↔
    (markReading xs q p words).equalValue (markReading xs q r words)
  apply first.trans
  change a*e = b*c ↔ markNumerator p words * e = markNumerator r words * c
  rw [markNumerator_eq xs q p words sameMark, markNumerator_eq xs q r words sameMark,
    mul_assoc words.length a e, mul_assoc words.length b c]
  exact ⟨congrArg (fun z => words.length*z), Nat.eq_of_mul_eq_mul_left live⟩

end Edition.MarkedTypeReading
#print axioms Edition.MarkedTypeReading.listedType_length
#print axioms Edition.MarkedTypeReading.markNumerator_eq
#print axioms Edition.MarkedTypeReading.same_mark_code
#print axioms Edition.MarkedTypeReading.before_reading_iff

#print axioms Edition.MarkedTypeReading.same_mark_determines
