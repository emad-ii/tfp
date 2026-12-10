import Edition.FiniteBayes
import Edition.GibbsStructural
set_option genInjectivity false

namespace Edition.OneReweighting
open Edition.Channel Edition.FiniteBayes
universe u v w
variable {A : Type u} {B : Type v} {W : Type w} [Weights W]

def massAfter (p : Law A W) (m : A → W) : W :=
  total p.support (fun a => p.mass a * m a)

/-- The normalized multiplication law uses exactly the given positive
total; no decision on any individual factor is made. -/
def weight (p : Law A W) (m : A → W) (ok : 0 < massAfter p m) : Law A W where
  support := p.support
  distinct := p.distinct
  mass a := p.mass a * m a
  offSupport a := (p.offSupport a).elim Or.inl
    (fun h => Or.inr ((congrArg (· * m a) h).trans (Weights.zeroMul _)))
  scale := massAfter p m
  positive := ok
  normalized := rfl

private theorem pointwiseTotal (xs : List A) (f g : A → W) (h : ∀ a, f a = g a) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + total xs f = g a + total xs g
    rw [h a, ih]

theorem posterior_exact (p : Law A W) (k : Kernel A B W) (b : B)
    (ok : 0 < (push p k).mass b) (a : A) :
    (posterior p k b ok).atPoint a =
      (weight p (fun x => k.weight x b) ok).atPoint a :=
  rfl

theorem gibbs_exact (p : Law A W) (m : A → W) (h : ∀ a, 0 < m a) (a : A) :
    (Edition.GibbsStructural.update p m h).atPoint a =
      (weight p m (Edition.GibbsStructural.update p m h).positive).atPoint a :=
  rfl

theorem normalize_once (p : Law A W) (m n : A → W)
    (hm : 0 < massAfter p m) (hmn : 0 < massAfter (weight p m hm) n) :
    ∃ h : 0 < massAfter p (fun a => m a * n a), ∀ a,
      Ratio.Equivalent ((weight (weight p m hm) n hmn).atPoint a)
        ((weight p (fun x => m x * n x) h).atPoint a) := by
  have mass (a : A) : (p.mass a * m a) * n a = p.mass a * (m a * n a) :=
    Weights.mulAssoc _ _ _
  have e : massAfter (weight p m hm) n = massAfter p (fun a => m a * n a) :=
    pointwiseTotal p.support _ _ mass
  refine ⟨e ▸ hmn, ?_⟩
  intro a
  change ((p.mass a * m a) * n a) * massAfter p (fun x => m x*n x) =
    (p.mass a * (m a * n a)) * massAfter (weight p m hm) n
  rw [mass a,e]

/-- Same reference and same recorded factors determine an order-invariant
readout when both intermediate normalizations are defined. This is not
a claim that adaptive channels supply the same factors in the other order. -/
theorem factors_commute (p : Law A W) (m n : A → W)
    (hm : 0 < massAfter p m) (hn : 0 < massAfter p n)
    (hmn : 0 < massAfter (weight p m hm) n) (hnm : 0 < massAfter (weight p n hn) m) :
    ∀ a, Ratio.Equivalent ((weight (weight p m hm) n hmn).atPoint a)
      ((weight (weight p n hn) m hnm).atPoint a) := by
  obtain ⟨h₁,e₁⟩ := normalize_once p m n hm hmn
  obtain ⟨h₂,e₂⟩ := normalize_once p n m hn hnm
  intro a
  apply Ratio.equivalent_trans (e₁ a)
  apply Ratio.equivalent_trans _ (Ratio.equivalent_symm (e₂ a))
  have localEq (x : A) : p.mass x * (m x * n x) = p.mass x * (n x * m x) :=
    congrArg (p.mass x * ·) (Weights.mulComm _ _)
  have totalEq : massAfter p (fun x => m x*n x) = massAfter p (fun x => n x*m x) :=
    pointwiseTotal p.support _ _ localEq
  change (p.mass a * (m a*n a)) * massAfter p (fun x => n x*m x) =
    (p.mass a * (n a*m a)) * massAfter p (fun x => m x*n x)
  rw [localEq a,totalEq]

end Edition.OneReweighting
#print axioms Edition.OneReweighting.posterior_exact
#print axioms Edition.OneReweighting.gibbs_exact
#print axioms Edition.OneReweighting.normalize_once
#print axioms Edition.OneReweighting.factors_commute
