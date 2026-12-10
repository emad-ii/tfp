import Edition.PositiveSectionMetric
set_option genInjectivity false

namespace Edition.SectionWeakMarkov
open OperationalContinuity PositiveSection PositiveSection.Dyadic

/-- The ordered version of pseudopositivity of y−x. This talks only about
all tests z and rejection of weak comparisons. -/
def PseudoGap (x y : Point) : Prop := ∀ z : Point, (¬ Le z x) ∨ (¬ Le y z)

def IntervalWMP : Prop := ∀ x y : Point, PseudoGap x y → Lt x y

theorem pseudoGap_of_output {f : Point → Point} (mon : Monotone interval target f)
    {x y : Point} (gap : Lt (f x) (f y)) : PseudoGap x y := by
  intro z
  rcases target.locate gap (f z) with left | right
  · exact Or.inl (fun rev => target.incompatible left (mon rev))
  · exact Or.inr (fun rev => target.incompatible right (mon rev))

theorem reflect_of_intervalWMP (principle : IntervalWMP) {f : Point → Point}
    (mon : Monotone interval target f) : Reflect interval target f :=
  fun {x y} gap => principle x y (pseudoGap_of_output mon gap)

def UnaryD2 : Prop := ∀ f : Point → Point, Monotone interval target f →
  DenseRangeBetween interval target f → Continuous f

def BinaryD2 : Prop := ∀ f : Point → Point → Point,
  (∀ y, Monotone interval target (fun x => f x y)) → (∀ x, Monotone interval target (f x)) →
  (∀ y, DenseRangeBetween interval target (fun x => f x y)) →
  (∀ x, DenseRangeBetween interval target (f x)) → JointContinuous f

theorem unary_of_intervalWMP (principle : IntervalWMP) : UnaryD2 :=
  fun _ mon dense => (continuous_iff_reflect mon dense).mpr (reflect_of_intervalWMP principle mon)

theorem binary_iff_unary : BinaryD2 ↔ UnaryD2 := by
  constructor
  · intro binary g mon dense
    let F := fun (x _ : Point) => g x
    have constantMono (x : Point) : Monotone interval target (F x) :=
      fun _ => interval.closed (fun self => interval.incompatible self (interval.weak self))
    have constantDense (x : Point) : DenseRangeBetween interval target (F x) := by
      intro a b low gap high
      exact False.elim (target.incompatible (target.leLt low gap) high)
    have joint := binary F (fun _ => mon) constantMono (fun _ => dense) constantDense
    intro x t
    obtain ⟨r,s,h⟩ := joint x zero t
    exact ⟨r,fun p near => h p zero near (ballSelf s zero)⟩
  · intro unary f ml mr dl dr
    exact jointContinuousOfReflect f ml mr dl dr
      (fun y => (continuous_iff_reflect (ml y) (dl y)).mp (unary _ (ml y) (dl y)))
      (fun x => (continuous_iff_reflect (mr x) (dr x)).mp (unary _ (mr x) (dr x)))

/-- Mandelkern's approximate intermediate values, in the actual dyadic
metric. The witness is a domain point, without requiring a selected modulus. -/
def ApproxIntermediate (f : Point → Point) : Prop :=
  ∀ x y t, Le (f x) t → Le t (f y) → ∀ r, ∃ z, Ball r t (f z)

theorem denseOfApproxIntermediate {f : Point → Point} (approx : ApproxIntermediate f) :
    DenseRangeBetween interval target f := by
  intro a b amin ab bmax
  obtain ⟨m,am,mb⟩ := target.between ab
  have lower := target.weak (target.leLt amin am)
  have upper := target.weak (target.ltLe mb bmax)
  obtain ⟨i,li⟩ := am
  obtain ⟨j,uj⟩ := mb
  obtain ⟨z,hit⟩ := approx zero one m lower upper (i+j)
  exact ⟨z,lowerBarrier li (Nat.le_add_right _ _) hit,upperBarrier uj (Nat.le_add_left _ _) hit⟩

/-- The proposed binary theorem entails the unary restricted reverse-
mathematics test by taking an operation constant in its second argument. -/
theorem binary_implies_monotone_AIVP (binary : BinaryD2) (f : Point → Point)
    (mon : Monotone interval target f) (approx : ApproxIntermediate f) : Continuous f :=
  binary_iff_unary.mp binary f mon (denseOfApproxIntermediate approx)

end Edition.SectionWeakMarkov

#print axioms Edition.SectionWeakMarkov.PseudoGap
#print axioms Edition.SectionWeakMarkov.IntervalWMP
#print axioms Edition.SectionWeakMarkov.pseudoGap_of_output
#print axioms Edition.SectionWeakMarkov.reflect_of_intervalWMP
#print axioms Edition.SectionWeakMarkov.UnaryD2
#print axioms Edition.SectionWeakMarkov.BinaryD2
#print axioms Edition.SectionWeakMarkov.unary_of_intervalWMP
#print axioms Edition.SectionWeakMarkov.binary_iff_unary
#print axioms Edition.SectionWeakMarkov.ApproxIntermediate
#print axioms Edition.SectionWeakMarkov.denseOfApproxIntermediate
#print axioms Edition.SectionWeakMarkov.binary_implies_monotone_AIVP
