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

/-- The labels in `p.support` carrying positive mass. -/
def activeSupport {H : Type} (p : Law H Nat) : List H :=
  p.support.filter (fun j => decide (0 < p.mass j))

private theorem filter_mem {H : Type} (l : List H) (pred : H → Bool) {j : H} :
    j ∈ l.filter pred ↔ j ∈ l ∧ pred j = true := by
  induction l with
  | nil =>
    exact ⟨fun h => False.elim (List.not_mem_nil h),
      fun h => False.elim (List.not_mem_nil h.1)⟩
  | cons x xs ih =>
    cases hx : pred x with
    | true =>
      rw [List.filter_cons_of_pos hx]
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.mem_cons_self, hx⟩
        | tail _ h => exact ⟨List.mem_cons_of_mem _ (ih.mp h).1, (ih.mp h).2⟩
      · intro h
        cases h.1 with
        | head => exact List.mem_cons_self
        | tail _ hm => exact List.mem_cons_of_mem _ (ih.mpr ⟨hm, h.2⟩)
    | false =>
      rw [List.filter_cons_of_neg (fun e => Bool.noConfusion (e.symm.trans hx))]
      constructor
      · intro h
        exact ⟨List.mem_cons_of_mem _ (ih.mp h).1, (ih.mp h).2⟩
      · intro h
        cases h.1 with
        | head => exact False.elim (Bool.noConfusion (h.2.symm.trans hx))
        | tail _ hm => exact ih.mpr ⟨hm, h.2⟩

theorem mem_activeSupport {H : Type} (p : Law H Nat) {j : H} :
    j ∈ activeSupport p ↔ j ∈ p.support ∧ 0 < p.mass j :=
  ⟨fun h => ⟨((filter_mem p.support _).mp h).1,
      of_decide_eq_true ((filter_mem p.support _).mp h).2⟩,
   fun h => (filter_mem p.support _).mpr ⟨h.1, decide_eq_true h.2⟩⟩

theorem active_from_positive {H : Type} (p : Law H Nat) (truth : H)
    (pos : 0 < p.mass truth) : truth ∈ activeSupport p :=
  (mem_activeSupport p).mpr ⟨supported_from_positive p truth pos, pos⟩

private theorem filter_nodup {H : Type} (l : List H) (pred : H → Bool) (nd : l.Nodup) :
    (l.filter pred).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases nd with
    | cons hnot nd' =>
      cases hx : pred x with
      | true =>
        rw [List.filter_cons_of_pos hx]
        exact .cons (fun y hy => hnot y ((filter_mem xs pred).mp hy).1) (ih nd')
      | false =>
        rw [List.filter_cons_of_neg (fun e => Bool.noConfusion (e.symm.trans hx))]
        exact ih nd'

theorem activeSupport_nodup {H : Type} (p : Law H Nat) : (activeSupport p).Nodup :=
  filter_nodup p.support _ p.distinct

private theorem sum_filter_zero {H : Type} (l : List H) (pred : H → Bool) (f : H → Nat)
    (hzero : ∀ j, pred j = false → f j = 0) :
    sum f l = sum f (l.filter pred) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : pred x with
    | true =>
      rw [List.filter_cons_of_pos hx]
      exact congrArg (Nat.add (f x)) ih
    | false =>
      rw [List.filter_cons_of_neg (fun e => Bool.noConfusion (e.symm.trans hx))]
      change f x + sum f xs = sum f (xs.filter pred)
      rw [hzero x hx, Nat.zero_add]
      exact ih

theorem sum_activeSupport {H : Type} (p : Law H Nat) (w : H → Nat) :
    sum (fun j => p.mass j * w j) p.support =
      sum (fun j => p.mass j * w j) (activeSupport p) :=
  sum_filter_zero p.support (fun j => decide (0 < p.mass j)) (fun j => p.mass j * w j)
    (fun j h => by
      cases hm : p.mass j with
      | zero => exact Nat.zero_mul (w j)
      | succ n =>
        rw [hm] at h
        exact False.elim (Bool.noConfusion (h.symm.trans (decide_eq_true (Nat.zero_lt_succ n)))))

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
    (separated : ∀ j ∈ activeSupport (posterior p k signal live), j ≠ truth →
      ∃ a ∈ k.support, k.weight truth a ≠ k.weight j a) :
    let reached := posterior p k signal live
    let ell := FiniteLearning.resolution k.scale
    let scale := 2*ell
    let rows := fun j a => scale*k.weight j a
    let cap := scale*k.scale
    let probe := fun j a => Sharp.discountedProbe ell (k.weight truth a) (k.weight j a)
    ∃ rivals, (activeSupport reached).Perm (truth :: rivals) ∧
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
    partition_distinct (active_from_positive reached truth pos) (activeSupport_nodup reached)
  exact ⟨rivals, split,
    fun history => (sum_activeSupport reached (fun j => likelihood (fun a => (2 * FiniteLearning.resolution k.scale) * k.weight j a) history)).trans (perm_sum _ split),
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

theorem exact_alarm_active {H A : Type} (p : Law H Nat) (rows : H → A → Nat)
    (truth : H) (rivals : List H) (split : (activeSupport p).Perm (truth :: rivals))
    (lo hi : Nat) (history : List A) :
    let f := fun j => p.mass j * likelihood (rows j) history
    let z := sum f p.support
    posteriorAlarm rows p.mass truth rivals lo hi history = true ↔
      0 < z ∧ lo*z ≤ hi * sum f rivals := by
  dsimp only
  rw [sum_activeSupport p (fun j => likelihood (rows j) history), perm_sum _ split]
  exact badPosterior_iff _ _ _ _

theorem positive_denominator {H A : Type} (p : Law H Nat) (rows : H → A → Nat)
    (truth : H) (rivals : List H) (split : p.support.Perm (truth :: rivals))
    (pos : 0 < p.mass truth) (history : List A)
    (live : 0 < likelihood (rows truth) history) :
    0 < sum (fun j => p.mass j * likelihood (rows j) history) p.support := by
  rw [perm_sum _ split]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos pos live) (Nat.le_add_right _ _)

theorem positive_denominator_active {H A : Type} (p : Law H Nat) (rows : H → A → Nat)
    (truth : H) (rivals : List H) (split : (activeSupport p).Perm (truth :: rivals))
    (pos : 0 < p.mass truth) (history : List A)
    (live : 0 < likelihood (rows truth) history) :
    0 < sum (fun j => p.mass j * likelihood (rows j) history) p.support := by
  rw [sum_activeSupport p (fun j => likelihood (rows j) history), perm_sum _ split]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos pos live) (Nat.le_add_right _ _)

#print axioms exact_alarm
#print axioms exact_alarm_active
#print axioms positive_denominator
#print axioms positive_denominator_active
#print axioms partition_distinct
#print axioms finite_learning_supported
#print axioms partition
#print axioms perm_sum
#print axioms supported_from_positive
#print axioms mem_activeSupport
#print axioms active_from_positive
#print axioms activeSupport_nodup
#print axioms sum_activeSupport
#print axioms denominator
end SupportAudit
