import Edition.FiniteRecords.NativeTree
set_option genInjectivity false
namespace PosteriorWindow
open NativeTree

/-- The first alarm stops the cylinder, so later alarms on its descendants
are not counted again. The word is stored in reverse acquisition order. -/
def firstFailure {A : Type} (alarm : List A → Bool) : (n : Nat) → List A → Cut A n
  | 0, h => if alarm h then .stop else .none
  | n+1, h => if alarm h then .stop else .split (fun a => firstFailure alarm n (a :: h))

def fromPrefix {A : Type} (alarm : List A → Bool) (future : Nat) :
    (skip : Nat) → List A → Delayed A future skip
  | 0, h => .immediate (firstFailure alarm future h)
  | skip+1, h => .later (fun a => fromPrefix alarm future skip (a :: h))

/-- This is the cross-multiplied loss test on the ordinary finite Bayes
posterior, using its actual positive denominator; no new update rule. -/
def badPosterior (low high trueMass rivalMass : Nat) : Bool :=
  decide (0 < trueMass+rivalMass ∧ low*(trueMass+rivalMass) ≤ high*rivalMass)

theorem badPosterior_iff (low high a b : Nat) :
    badPosterior low high a b = true ↔ 0 < a+b ∧ low*(a+b) ≤ high*b :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem finite_first_crossing_budget {A : Type} (xs : List A) (probe : A → Nat)
    (cap N M : Nat) (h : sum probe xs ≤ cap) (alarm : List A → Bool) :
    delayedWeight xs probe cap (fromPrefix alarm M N []) ≤ (sum probe xs)^N * cap^M :=
  delayed_bound xs probe cap h (fromPrefix alarm M N [])

def likelihood {A : Type} (row : A → Nat) : List A → Nat
  | [] => 1
  | x :: xs => row x * likelihood row xs

def posteriorAlarm {A H : Type} (rows : H → A → Nat)
    (priors : H → Nat) (truth : H) (rivals : List H)
    (low high : Nat) (history : List A) : Bool :=
  badPosterior low high
    (priors truth * likelihood (rows truth) history)
    (sum (fun j => priors j * likelihood (rows j) history) rivals)

theorem actual_alarm_budget {A H : Type} (xs : List A) (probe : A → Nat)
    (cap N M : Nat) (h : sum probe xs ≤ cap) (rows : H → A → Nat)
    (priors : H → Nat) (truth : H) (rivals : List H) (low high : Nat) :
    delayedWeight xs probe cap (fromPrefix (posteriorAlarm rows priors truth rivals low high) M N [])
      ≤ (sum probe xs)^N * cap^M :=
  finite_first_crossing_budget xs probe cap N M h _

theorem at_least_one_small (a b t : Nat) (h : a*b ≤ t*t) : a ≤ t ∨ b ≤ t := by
  cases Nat.le_total a t with
  | inl ha => exact Or.inl ha
  | inr hta =>
    cases Nat.le_total b t with
    | inl hb => exact Or.inr hb
    | inr htb =>
      by_cases eq : a=t
      · exact Or.inl (Nat.le_of_eq eq)
      · have ht : t<a := Nat.lt_of_le_of_ne hta (fun e => eq e.symm)
        by_cases ez : b=0
        · exact Or.inr (ez ▸ Nat.zero_le t)
        · have bz : 0<b := Nat.pos_of_ne_zero ez
          have e := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t htb)
            (Nat.mul_lt_mul_of_pos_right ht bz)
          exact False.elim (Nat.not_lt_of_ge h e)

theorem point_overlap_mass (A B P Q Z U T : Nat)
    (ha : A ≤ U*P) (hb : B ≤ U*Q) (haz : A ≤ Z) (hbz : B ≤ Z)
    (overlap : P*Q ≤ T*T) : A*B ≤ Z*(U*T) := by
  cases at_least_one_small P Q T overlap with
  | inl h =>
    have ht := Nat.le_trans ha (Nat.mul_le_mul_left U h)
    exact Nat.le_trans (Nat.mul_le_mul ht hbz) (Nat.le_of_eq (Nat.mul_comm (U*T) Z))
  | inr h =>
    have ht := Nat.le_trans hb (Nat.mul_le_mul_left U h)
    exact Nat.mul_le_mul haz ht

private theorem sum_mono {H : Type} (xs : List H) (a b : H → Nat)
    (le : ∀ i ∈ xs, a i ≤ b i) : sum a xs ≤ sum b xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le x List.mem_cons_self)
      (ih (fun i hi => le i (List.mem_cons_of_mem _ hi)))

private theorem sum_mul_left {H : Type} (xs : List H) (f : H → Nat) (n : Nat) :
    sum (fun i => n*f i) xs = n*sum f xs := by
  induction xs with
  | nil => exact (Nat.mul_zero n).symm
  | cons x xs ih =>
    change n*f x + sum (fun i => n*f i) xs = n*(f x+sum f xs)
    rw [ih, mul_add0]

/-- A bad actual Bayes posterior bounds true-cylinder mass by the sum of
rival overlaps. All terms are cross-multiplied natural counts. -/
theorem point_alarm_mass {H : Type} (xs : List H) (B Q T : H → Nat)
    (A P Z U lo hi : Nat) (hz : 0<Z) (ha : A≤U*P) (haz : A≤Z)
    (hb : ∀ i ∈ xs, B i≤U*Q i) (hbz : ∀ i ∈ xs, B i≤Z)
    (hprod : ∀ i ∈ xs, P*Q i ≤ T i*T i)
    (alarm : lo*Z ≤ hi*sum B xs) :
    lo*A ≤ hi*(U*sum T xs) := by
  have h₁ : A*lo*Z ≤ hi*(A*sum B xs) := by
    calc
      A*lo*Z = A*(lo*Z) := mul_assoc0 _ _ _
      _ ≤ A*(hi*sum B xs) := Nat.mul_le_mul_left _ alarm
      _ = hi*(A*sum B xs) := by
        rw [← mul_assoc0 A hi, Nat.mul_comm A hi, mul_assoc0]
  have h₂ : A*sum B xs ≤ Z*(U*sum T xs) := by
    rw [← sum_mul_left xs B A, ← sum_mul_left xs T U, ← sum_mul_left]
    exact sum_mono xs _ _ (fun i hi0 =>
      point_overlap_mass A (B i) P (Q i) Z U (T i) ha (hb i hi0) haz
        (hbz i hi0) (hprod i hi0))
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    lo*A*Z = A*lo*Z := by rw [Nat.mul_comm lo A]
    _ ≤ hi*(A*sum B xs) := h₁
    _ ≤ hi*(Z*(U*sum T xs)) := Nat.mul_le_mul_left hi h₂
    _ = (hi*(U*sum T xs))*Z := by
      rw [Nat.mul_comm Z, ← mul_assoc0]

#print axioms point_alarm_mass
#print axioms point_overlap_mass
#print axioms at_least_one_small
#print axioms badPosterior_iff
#print axioms finite_first_crossing_budget
#print axioms actual_alarm_budget
end PosteriorWindow
