import Edition.FiniteBayes
import Edition.FiniteRecords.Capstone
set_option genInjectivity false
namespace SamePosterior
open NativeTree PosteriorWindow TreeLift Capstone
open Edition.FiniteBayes

theorem total_eq_sum {A : Type} (l : List A) (f : A → Nat) :
    total l f = sum f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a + total l f = f a + sum f l
    exact congrArg (Nat.add (f a)) ih

theorem mass_le_scale {H : Type} (p : Law H Nat) (j : H) : p.mass j ≤ p.scale := by
  cases p.offSupport j with
  | inl m =>
    have e : sum p.mass p.support = p.scale :=
      (total_eq_sum p.support p.mass).symm.trans p.normalized
    exact e ▸ sum_dominates p.support p.mass j m
  | inr z =>
    rw [z]
    exact Nat.zero_le _

/-- Reuse the reached law, not an independently supplied prior, and
reuse the observed channel as the finite repeat protocol. Multiplying
all row numerators and their common denominator by the same scale is
only a representation change. -/
theorem from_reached_posterior {H A : Type} (p : Law H Nat) (k : Kernel H A Nat)
    (signal : A) (live : 0 < (push p k).mass signal) (truth : H)
    (rivals : List H) (scale : Nat) (probe : H → A → Nat) (lo hi N m : Nat)
    (cell : ∀ j ∈ rivals, ∀ a,
      (scale*k.weight truth a)*(scale*k.weight j a) ≤ probe j a*probe j a)
    (budget : ∀ j ∈ rivals, sum (probe j) k.support ≤ scale*k.scale) :
    let reached := posterior p k signal live
    let rows := fun j a => scale*k.weight j a
    let cap := scale*k.scale
    (lo*reached.mass truth)*delayedWeight k.support (rows truth) cap
      (fromPrefix (posteriorAlarm rows reached.mass truth rivals lo hi) m N []) ≤
      sum (fun j => (hi*reached.scale)*((sum (probe j) k.support)^N*cap^m)) rivals := by
  dsimp only
  exact actual_posterior_window k.support rivals (fun j a => scale*k.weight j a) probe
    (posterior p k signal live).mass truth (posterior p k signal live).scale (scale*k.scale) lo hi N m
    (mass_le_scale (posterior p k signal live)) cell budget

#print axioms mass_le_scale
#print axioms from_reached_posterior
end SamePosterior
