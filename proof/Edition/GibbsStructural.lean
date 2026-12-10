import Edition.FiniteBayes

namespace Edition.GibbsStructural
open Edition.Channel Edition.FiniteBayes
universe u v
variable {X : Type u} {W : Type v} [Weights W]

private theorem posAdd {x : W} (h : 0 < x) (y : W) : 0 < x + y := by
  rcases Weights.zeroOrPositive y with rfl | hh
  · rw [Weights.addComm, Weights.zeroAdd]
    exact h
  · exact Weights.trans (by rw [Weights.addComm, Weights.zeroAdd]; exact h)
      (Weights.addStrict x hh)

private theorem sumPos {p : X → W} (m : X → W) (hm : ∀ x, 0 < m x) (xs : List X)
    (pos : 0 < total xs p) : 0 < total xs (fun x => p x * m x) := by
  induction xs with
  | nil => exact (Weights.irrefl _ pos).elim
  | cons x xs ih =>
    rcases Weights.zeroOrPositive (p x) with h | h
    · have ht : 0 < total xs p := by
        change 0 < p x + total xs p at pos
        rw [h, Weights.zeroAdd] at pos
        exact pos
      change 0 < p x * m x + total xs (fun y => p y * m y)
      rw [h, Weights.zeroMul, Weights.zeroAdd]
      exact ih ht
    · exact posAdd (positiveProduct h (hm x)) _

def update (p : Law X W) (m : X → W) (hm : ∀ x, 0 < m x) : Law X W where
  support := p.support
  distinct := p.distinct
  mass x := p.mass x * m x
  offSupport x := (p.offSupport x).elim Or.inl (fun hz => Or.inr ((congrArg (fun r => r * m x) hz).trans (Weights.zeroMul _)))
  scale := total p.support (fun x => p.mass x * m x)
  positive := sumPos m hm p.support (p.normalized.symm ▸ p.positive)
  normalized := rfl

theorem support_iff (p : Law X W) (m : X → W) (hm : ∀ x, 0 < m x) (x : X) :
    0 < (update p m hm).mass x ↔ 0 < p.mass x := by
  refine ⟨fun h => ?_, fun h => positiveProduct h (hm x)⟩
  rcases Weights.zeroOrPositive (p.mass x) with hz | hpos
  · change 0 < p.mass x * m x at h
    rw [hz,Weights.zeroMul] at h
    exact (Weights.irrefl _ h).elim
  · exact hpos

/-- Full coordinate-level characterization by the very same normalizer that
is computed from the given reference and multipliers. No optimizer supplied. -/
theorem normalized_iff (p q : Law X W) (m : X → W) (hm : ∀ x, 0 < m x) :
    (∀ x, Ratio.Equivalent (q.atPoint x) ((update p m hm).atPoint x)) ↔
      ∀ x, q.mass x * total p.support (fun i => p.mass i * m i) =
        (p.mass x * m x) * q.scale :=
  Iff.rfl

private theorem sumScale (xs : List X) (f : X → W) (c : W) :
    total xs (fun i => c * f i) = c * total xs f := by
  induction xs with
  | nil => change 0 = c * 0; rw [Weights.mulComm c, Weights.zeroMul]
  | cons x xs ih =>
    change c * f x + total xs (fun i => c * f i) = c * (f x + total xs f)
    rw [ih, Weights.distribute]

private theorem sumCongr (xs : List X) (f g : X → W) (he : ∀ i, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + total xs f = g x + total xs g
    rw [he x, ih]

/-- Multiplying all factors by one positive constant leaves every output
probability unchanged (e.g. adding one common offset to the energy). -/
theorem sameShift (p : Law X W) (m : X → W) (hm : ∀ x, 0 < m x)
    (c : W) (hc : 0 < c) (x : X) :
    Ratio.Equivalent ((update p (fun i => c * m i) (fun i => positiveProduct hc (hm i))).atPoint x)
      ((update p m hm).atPoint x) := by
  let wt := fun i => p.mass i * m i
  have localMul (i : X) : p.mass i * (c * m i) = c * wt i := by
    change p.mass i * (c * m i) = c * (p.mass i * m i)
    rw [← Weights.mulAssoc, Weights.mulComm (p.mass i) c, Weights.mulAssoc]
  change p.mass x * (c * m x) * total p.support wt =
    wt x * total p.support (fun i => p.mass i * (c * m i))
  rw [localMul, sumCongr _ _ _ localMul, sumScale]
  calc
    (c * wt x) * total p.support wt = (wt x * c) * total p.support wt :=
      congrArg (fun y => y * total p.support wt) (Weights.mulComm _ _)
    _ = _ := Weights.mulAssoc _ _ _

end Edition.GibbsStructural
#print axioms Edition.GibbsStructural.update
#print axioms Edition.GibbsStructural.support_iff
#print axioms Edition.GibbsStructural.normalized_iff
#print axioms Edition.GibbsStructural.sameShift
