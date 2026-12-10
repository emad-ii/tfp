import Edition.FiniteRecords.FiniteLearning
set_option genInjectivity false
namespace SupportAudit
open NativeTree PosteriorWindow TreeLift Edition.FiniteBayes

theorem partition {H : Type} {l : List H} {truth : H} (h : truth ∈ l) :
    ∃ rivals, l.Perm (truth :: rivals) := by
  induction h with
  | head t => exact ⟨t, List.Perm.refl _⟩
  | tail a h ih =>
    obtain ⟨rivals,p⟩ := ih
    exact ⟨a :: rivals, List.Perm.trans (List.Perm.cons a p) (List.Perm.swap truth a rivals)⟩

theorem perm_sum {H : Type} (f : H → Nat) {l k : List H} (p : l.Perm k) :
    sum f l = sum f k := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (Nat.add (f x)) ih
  | swap x y t => exact Nat.add_left_comm (f y) (f x) (sum f t)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem supported_from_positive {H : Type} (p : Law H Nat) (truth : H)
    (pos : 0 < p.mass truth) : truth ∈ p.support := by
  cases p.offSupport truth with
  | inl h => exact h
  | inr h => exact False.elim (Nat.lt_irrefl 0 (h ▸ pos))

theorem denominator {H A : Type} (p : Law H Nat) (rows : H → A → Nat)
    (truth : H) (pos : 0 < p.mass truth) :
    ∃ rivals, p.support.Perm (truth :: rivals) ∧ ∀ history,
    sum (fun j => p.mass j * likelihood (rows j) history) p.support =
      p.mass truth * likelihood (rows truth) history +
      sum (fun j => p.mass j * likelihood (rows j) history) rivals := by
  obtain ⟨rivals, split⟩ := partition (supported_from_positive p truth pos)
  exact ⟨rivals, split, fun history => perm_sum _ split⟩

theorem partition_distinct {H : Type} {l : List H} {truth : H}
    (h : truth ∈ l) (nd : l.Nodup) :
    ∃ rivals, l.Perm (truth :: rivals) ∧
      (∀ j ∈ rivals, j ∈ l ∧ j ≠ truth) := by
  induction h with
  | head t =>
    cases nd with
    | cons no _ =>
      exact ⟨t, List.Perm.refl _, fun j hj => ⟨List.mem_cons_of_mem _ hj,
          fun e => no j hj e.symm⟩⟩
  | tail a h ih =>
    cases nd with
    | cons no nd =>
      obtain ⟨rivals, p, hr⟩ := ih nd
      refine ⟨a :: rivals, List.Perm.trans (List.Perm.cons a p)
        (List.Perm.swap truth a rivals), ?_⟩
      intro j hj
      cases hj with
      | head => exact ⟨List.mem_cons_self, no _ h⟩
      | tail _ hj => exact ⟨List.mem_cons_of_mem _ (hr _ hj).1, (hr _ hj).2⟩

theorem finite_learning_supported {H A : Type} (p : Law H Nat) (k : Kernel H A Nat)
    (signal : A) (live : 0 < (push p k).mass signal) (truth : H)
    (pos : 0 < (posterior p k signal live).mass truth)
    (lo hi N m : Nat)
    (separated : ∀ j ∈ (posterior p k signal live).support, j ≠ truth →
      ∃ a ∈ k.support, k.weight truth a ≠ k.weight j a) :
    let reached := posterior p k signal live
    let ell := FiniteLearning.resolution k.scale
    let scale := 2*ell
    let rows := fun j a => scale*k.weight j a
    let cap := scale*k.scale
    let probe := fun j a => Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)
    ∃ rivals, reached.support.Perm (truth :: rivals) ∧
    (∀ history,
      sum (fun j => reached.mass j * likelihood (rows j) history) reached.support =
        reached.mass truth * likelihood (rows truth) history +
        sum (fun j => reached.mass j * likelihood (rows j) history) rivals) ∧
    (∀ j ∈ rivals, sum (probe j) k.support < cap) ∧
    (lo*reached.mass truth)*delayedWeight k.support (rows truth) cap
      (fromPrefix (posteriorAlarm rows reached.mass truth rivals lo hi) m N []) ≤
      sum (fun j => (hi*reached.scale)*((sum (probe j) k.support)^N*cap^m)) rivals := by
  dsimp only
  let reached := posterior p k signal live
  obtain ⟨rivals, split, included⟩ :=
    partition_distinct (supported_from_positive reached truth pos) reached.distinct
  exact ⟨rivals, split, fun history => perm_sum _ split,
    (FiniteLearning.finite_learning p k signal live truth rivals lo hi N m
    (fun j h => separated j (included j h).1 (included j h).2)).2⟩

theorem exact_alarm {H A : Type} (p : Law H Nat) (rows : H → A → Nat)
    (truth : H) (rivals : List H) (split : p.support.Perm (truth :: rivals))
    (lo hi : Nat) (history : List A) :
    let f := fun j => p.mass j * likelihood (rows j) history
    let z := sum f p.support
    posteriorAlarm rows p.mass truth rivals lo hi history = true ↔
      0 < z ∧ lo*z ≤ hi * sum f rivals := by
  dsimp only
  rw [perm_sum _ split]
  exact badPosterior_iff _ _ _ _

theorem positive_denominator {H A : Type} (p : Law H Nat) (rows : H → A → Nat)
    (truth : H) (rivals : List H) (split : p.support.Perm (truth :: rivals))
    (pos : 0 < p.mass truth) (history : List A)
    (live : 0 < likelihood (rows truth) history) :
    0 < sum (fun j => p.mass j * likelihood (rows j) history) p.support := by
  rw [perm_sum _ split]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos pos live) (Nat.le_add_right _ _)

#print axioms exact_alarm
#print axioms positive_denominator
#print axioms partition_distinct
#print axioms finite_learning_supported
#print axioms partition
#print axioms perm_sum
#print axioms supported_from_positive
#print axioms denominator
end SupportAudit
