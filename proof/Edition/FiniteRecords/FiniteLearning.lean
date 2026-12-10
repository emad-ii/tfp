import Edition.FiniteRecords.SamePosterior
import Edition.FiniteRecords.Sharp
set_option genInjectivity false
namespace FiniteLearning
open NativeTree PosteriorWindow Capstone
open Edition.FiniteBayes

def resolution (B : Nat) : Nat := (B+B)+(B+B)

theorem cell_le_scale {H A : Type} (k : Kernel H A Nat) (j : H) (a : A) :
    k.weight j a ≤ k.scale := by
  cases k.offSupport j a with
  | inl hm =>
    have e : sum (k.weight j) k.support = k.scale :=
      (SamePosterior.total_eq_sum k.support (k.weight j)).symm.trans (k.normalized j)
    exact e ▸ sum_dominates k.support (k.weight j) a hm
  | inr hz =>
    rw [hz]
    exact Nat.zero_le _

/-- The overlap probes are computed from the original channel, not a
new parameter. The very same reached posterior supplies the initial
masses. Distinct here means an exhibited different reading in the
actual finite signal alphabet for each competing row. -/
theorem finite_learning {H A : Type} (p : Law H Nat) (k : Kernel H A Nat)
    (signal : A) (live : 0 < (push p k).mass signal) (truth : H)
    (rivals : List H) (lo hi N m : Nat)
    (separated : ∀ j ∈ rivals, ∃ a ∈ k.support, k.weight truth a ≠ k.weight j a) :
    let reached := posterior p k signal live
    let ell := resolution k.scale
    let scale := 2*ell
    let rows := fun j a => scale*k.weight j a
    let cap := scale*k.scale
    let probe := fun j a => Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)
    (∀ j ∈ rivals, sum (probe j) k.support +
       sum (fun a => Sharp.penalty (k.weight truth a) (k.weight j a)) k.support = cap) ∧
    (∀ j ∈ rivals, sum (probe j) k.support < cap) ∧
    (lo*reached.mass truth)*delayedWeight k.support (rows truth) cap
      (fromPrefix (posteriorAlarm rows reached.mass truth rivals lo hi) m N []) ≤
      sum (fun j => (hi*reached.scale)*((sum (probe j) k.support)^N*cap^m)) rivals := by
  dsimp only
  let controls (j : H) : Prop :=
    let ell := resolution k.scale
    (∀ a, (2*ell*k.weight truth a)*(2*ell*k.weight j a) ≤
      Sharp.discountedProbe ell (k.weight truth a) (k.weight j a) *
      Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)) ∧
    (sum (fun a => Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)) k.support +
      sum (fun a => Sharp.penalty (k.weight truth a) (k.weight j a)) k.support = 2*ell*k.scale) ∧
    sum (fun a => Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)) k.support < 2*ell*k.scale
  have verify : ∀ j ∈ rivals, controls j := by
    intro j h
    obtain ⟨a, ha, different⟩ := separated j h
    exact Sharp.sharpened_overlap k.support (k.weight truth) (k.weight j) k.scale
      ((SamePosterior.total_eq_sum k.support _).symm.trans (k.normalized truth))
      ((SamePosterior.total_eq_sum k.support _).symm.trans (k.normalized j))
      (cell_le_scale k truth) (cell_le_scale k j) a ha different
  refine ⟨fun j h => (verify j h).2.1, fun j h => (verify j h).2.2, ?_⟩
  exact SamePosterior.from_reached_posterior p k signal live truth rivals
    (2*resolution k.scale)
    (fun j a => Sharp.discountedProbe (resolution k.scale) (k.weight truth a) (k.weight j a))
    lo hi N m (fun j h => (verify j h).1) (fun j h => Nat.le_of_lt (verify j h).2.2)

#print axioms cell_le_scale
#print axioms finite_learning
end FiniteLearning
