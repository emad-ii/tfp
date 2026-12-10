import Edition.PosteriorEnvelope
set_option genInjectivity false
namespace Edition.ObservableReplay
open FiniteBayes ChannelHistory PosteriorEnvelope

universe u v
variable {A : Type u} {B : Type v}

def observations (k : Kernel A B Nat) (s : B) : Nat → List (Step A B Nat)
  | 0 => []
  | n+1 => (k,s)::observations k s n

theorem exact_power (p : Law A Nat) (k : Kernel A B Nat) (s : B) (x : A) (n : Nat) :
    raw p.mass (observations k s n) x = p.mass x*(k.weight x s)^n := by
  rw [rawProduct]
  apply congrArg (p.mass x * ·)
  induction n with
  | zero => rfl
  | succ n h =>
    change (k.weight x s)*productOf (observations k s n) _ = _
    rw [h,Nat.pow_succ,Nat.mul_comm]

private theorem listed_le (L : List A) (f : A → Nat) (x : A) (hx : x∈L) :
    f x ≤ total L f := by
  induction hx with
  | head => exact Nat.le_add_right _ _
  | tail _ _ h => exact Nat.le_trans h (Nat.le_add_left _ _)

private theorem certain_mass (p : Law A Nat) (k : Kernel A B Nat) (t : A) (s : B)
    (pt : 0<p.mass t) (trueRow : k.weight t s=k.scale) :
    0 < eventMass p (fun x => decide (k.weight x s=k.scale)) := by
  let near := fun x => decide (k.weight x s=k.scale)
  have mem : t∈p.support := (p.offSupport t).resolve_right (Nat.ne_of_gt pt)
  have b := listed_le p.support (fun x => if near x then p.mass x else 0) t mem
  have yes : near t=true := decide_eq_true trueRow
  rw [yes] at b
  exact Nat.lt_of_lt_of_le pt b

theorem at_most_scale (k : Kernel A B Nat) (x : A) (s : B) : k.weight x s ≤ k.scale := by
  cases k.offSupport x s with
  | inl h => exact k.normalized x ▸ listed_le k.support (k.weight x) s h
  | inr h => exact h ▸ Nat.zero_le _

/-- All sample sizes, for a deterministic true row. The finite report learns
the whole class of rows certain to emit s. The certificate computes its gap
from the original common integer scale and the actual competing rows. -/
theorem certain_observation (p : Law A Nat) (k : Kernel A B Nat) (t : A) (s : B)
    (pt : 0<p.mass t) (trueRow : k.weight t s=k.scale) (n : Nat) :
    let near := fun x => decide (k.weight x s=k.scale)
    let far := fun x => decide (k.weight x s<k.scale)
    ∃ q : Law A Nat, Replay p (observations k s n) q ∧
      HistoryCompatible p (observations k s n) q.atPoint ∧
      eventMass q far * (eventMass p near * k.scale^n) ≤
        (eventMass p far * k.scale.pred^n) * q.scale := by
  let near := fun x => decide (k.weight x s=k.scale)
  let far := fun x => decide (k.weight x s<k.scale)
  have tpos := certain_mass p k t s pt trueRow
  apply finitePosteriorEnvelope p _ near far (k.scale^n) (k.scale.pred^n) tpos (Nat.pow_pos k.positive)
  · intro x _ h
    have eq : k.weight x s = k.scale := of_decide_eq_true h
    rw [exact_power,eq]
    exact Nat.le_refl _
  · intro x _ h
    have lt : k.weight x s < k.scale := of_decide_eq_true h
    rw [exact_power]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pred_of_lt lt) n)

private theorem leftComm (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←Arithmetic.mul_assoc,Nat.mul_comm a b,Arithmetic.mul_assoc]

private theorem growth (r n : Nat) : r^n*(r+n) ≤ (r+1)^n*r := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have shift : r*(r+n+1) ≤ (r+n)*(r+1) := by
      rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_comm r (r+n)]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    calc
      r^(n+1)*(r+(n+1)) = r^n*(r*(r+n+1)) := by
        rw [Nat.pow_succ,Arithmetic.mul_assoc,Nat.add_succ]
      _ ≤ r^n*((r+n)*(r+1)) := Nat.mul_le_mul_left _ shift
      _ ≤ ((r+1)^n*r)*(r+1) := by
        rw [←Arithmetic.mul_assoc]
        exact Nat.mul_le_mul_right _ ih
      _ = (r+1)^(n+1)*r := by
        rw [Nat.pow_succ,Arithmetic.mul_assoc,Arithmetic.mul_assoc,Nat.mul_comm r (r+1)]

private theorem sufficiently_late (r j n : Nat) (hn : j*r+1≤n) : j*r^n ≤ (r+1)^n := by
  cases r with
  | zero =>
    have pos : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
    rw [Nat.zero_pow pos,Nat.mul_zero]
    exact Nat.zero_le _
  | succ r =>
    have cross : (j*(r+1)^n)*(r+1) ≤ (r+2)^n*(r+1) := calc
      _ = ((r+1)^n)*(j*(r+1)) := by rw [Arithmetic.mul_assoc,leftComm]
      _ ≤ ((r+1)^n)*((r+1)+n) := Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.le_trans (Nat.le_succ _) hn) (Nat.le_add_left _ _))
      _ ≤ _ := growth _ _
    exact Nat.le_of_mul_le_mul_right cross (Nat.zero_lt_succ _)

/-- Every reciprocal tolerance is reached on all sufficiently long supported
replays. At cells sharing the certain observation the history supplies no
test separating their labels. -/
theorem certain_concentration (p : Law A Nat) (k : Kernel A B Nat) (t : A) (s : B)
    (pt : 0<p.mass t) (trueRow : k.weight t s=k.scale) (j : Nat) :
    let far := fun x => decide (k.weight x s<k.scale)
    ∀ n, (j*eventMass p far)*k.scale.pred+1≤n →
      ∃ q : Law A Nat, Replay p (observations k s n) q ∧
        HistoryCompatible p (observations k s n) q.atPoint ∧ j*eventMass q far ≤ q.scale := by
  intro far n late
  let near := fun x => decide (k.weight x s=k.scale)
  obtain ⟨q,replay,history,bound⟩ := certain_observation p k t s pt trueRow n
  refine ⟨q,replay,history,?_⟩
  have bright := certain_mass p k t s pt trueRow
  have extra : k.scale^n ≤ eventMass p near*k.scale^n := Nat.le_mul_of_pos_left _ bright
  have small := sufficiently_late k.scale.pred (j*eventMass p far) n late
  have next : k.scale.pred+1 = k.scale := Nat.succ_pred_eq_of_pos k.positive
  rw [next] at small
  have b := Nat.mul_le_mul_left j (Nat.le_trans (Nat.mul_le_mul_left (eventMass q far) extra) bound)
  apply Nat.le_of_mul_le_mul_right (c := k.scale^n) _ (Nat.pow_pos k.positive)
  calc
    (j*eventMass q far)*k.scale^n = j*(eventMass q far*k.scale^n) := Arithmetic.mul_assoc _ _ _
    _ ≤ j*((eventMass p far*k.scale.pred^n)*q.scale) := b
    _ = ((j*eventMass p far)*k.scale.pred^n)*q.scale := by rw [←Arithmetic.mul_assoc,←Arithmetic.mul_assoc]
    _ ≤ k.scale^n*q.scale := Nat.mul_le_mul_right _ small
    _ = q.scale*k.scale^n := Nat.mul_comm _ _

private theorem total_congr (L : List A) (f g : A → Nat) (eq : ∀ x,f x=g x) :
    total L f=total L g := by
  induction L with
  | nil => rfl
  | cons i L ih => exact (congrArg (· + total L f) (eq i)).trans (congrArg (g i + ·) ih)

theorem all_replays (p : Law A Nat) (k : Kernel A B Nat) (t : A) (s : B)
    (pt : 0<p.mass t) (trueRow : k.weight t s=k.scale) (j n : Nat) (r : Law A Nat)
    (replay : Replay p (observations k s n) r)
    (late : (j*eventMass p (fun x => decide (k.weight x s<k.scale)))*k.scale.pred+1≤n) :
    j*eventMass r (fun x => decide (k.weight x s<k.scale)) ≤ r.scale := by
  let far := fun x => decide (k.weight x s<k.scale)
  obtain ⟨q,rep,_,bound⟩ := certain_concentration p k t s pt trueRow j n late
  have hq := replayReading rep
  have hr := replayReading replay
  have eq : eventMass r far = eventMass q far := by
    unfold eventMass
    rw [hr.1,hq.1]
    exact total_congr _ _ _ (fun x => congrArg (fun v => if far x then v else 0)
      ((hr.2.2 x).trans (hq.2.2 x).symm))
  change j*eventMass r far ≤ r.scale
  rw [eq,hr.2.1,←hq.2.1]
  exact bound

/-- At equal retained likelihoods the actual posterior preserves prior odds,
including the boundary where one count vanishes. -/
theorem equal_likelihood_odds {p q : Law A Nat} {h : List (Step A B Nat)} (proof : Replay p h q)
    (x y : A) (same : ∀ e, e∈h → e.1.weight x e.2=e.1.weight y e.2) :
    q.mass x*p.mass y = q.mass y*p.mass x := by
  have products (l : List (Step A B Nat)) (equal : ∀ e, e∈l → e.1.weight x e.2=e.1.weight y e.2) :
      productOf l (fun e => e.1.weight x e.2)=productOf l (fun e => e.1.weight y e.2) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      exact (congrArg (· * productOf l (fun f => f.1.weight x f.2)) (equal e (.head _))).trans
        (congrArg (e.1.weight y e.2 * ·) (ih (fun f hf => equal f (.tail _ hf))))
  have ident := products h same
  rw [(replayReading proof).2.2 x,(replayReading proof).2.2 y,rawProduct,rawProduct,ident]
  conv => lhs; simp only [Arithmetic.mul_assoc,leftComm,Nat.mul_comm]
  all_goals conv => rhs; simp only [Arithmetic.mul_assoc,leftComm,Nat.mul_comm]

theorem excluded_stays_zero {p q : Law A Nat} {h : List (Step A B Nat)} (proof : Replay p h q)
    (x : A) (excluded : p.mass x=0) : q.mass x=0 := by
  rw [(replayReading proof).2.2 x,rawProduct,excluded,Nat.zero_mul]

end Edition.ObservableReplay
#print axioms Edition.ObservableReplay.exact_power
#print axioms Edition.ObservableReplay.certain_observation
#print axioms Edition.ObservableReplay.certain_concentration
#print axioms Edition.ObservableReplay.all_replays
#print axioms Edition.ObservableReplay.equal_likelihood_odds
#print axioms Edition.ObservableReplay.excluded_stays_zero
