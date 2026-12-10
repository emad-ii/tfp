import Edition.FiniteBayes


set_option genInjectivity false

namespace Edition.ChannelHistory

open Edition.Channel Edition.FiniteBayes

universe u v w
variable {W : Type u} [Weights W] {A : Type v} {B : Type w}

/-- Each observation retains its actual conditional channel at that history.
The same kernel in every position gives the independent repeated model. -/
abbrev Step (A : Type v) (B : Type w) (W : Type u) [Weights W] := Kernel A B W × B

def raw (mass : A → W) (h : List (Step A B W)) (a : A) : W :=
  match h with
  | [] => mass a
  | pair :: tail => raw (fun i => jointNumeratorOf mass pair i) tail a
where
  jointNumeratorOf (f : A → W) (p : Step A B W) (i : A) := f i * p.1.weight i p.2

def retainedMass (p : Law A W) (h : List (Step A B W)) : W := total p.support (raw p.mass h)

private theorem sumCongr (xs : List A) (f g : A → W) (eq : ∀ a, a ∈ xs → f a = g a) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    show f a + total as f = g a + total as g
    rw [eq a (.head _), ih (fun x m => eq x (.tail _ m))]

private theorem sumZero (xs : List A) : total xs (fun _ => (0:W)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    show 0 + total as (fun _ => (0:W)) = 0
    rw [Weights.zeroAdd,ih]

private theorem positiveAddition {a : W} (ha : 0 < a) (b : W) : 0 < a+b := by
  rcases Weights.zeroOrPositive b with rfl | hb
  · rw [Weights.addComm,Weights.zeroAdd]
    exact ha
  · have hs := Weights.addStrict a hb
    rw [Weights.addComm a 0,Weights.zeroAdd] at hs
    exact Weights.trans ha hs

private theorem summandZero (xs : List A) (f : A → W) (z : total xs f = 0) {a : A}
    (mem : a ∈ xs) : f a = 0 := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    change f x + total xs f = 0 at z
    cases mem with
    | head =>
        rcases Weights.zeroOrPositive (f a) with e | pos
        · exact e
        · exact False.elim (Weights.irrefl _ (z ▸ positiveAddition pos _))
    | tail _ m =>
        apply ih _ m
        rcases Weights.zeroOrPositive (total xs f) with e | pos
        · exact e
        · have zz : total xs f + f x = 0 := (Weights.addComm _ _).trans z
          exact False.elim (Weights.irrefl _ (zz ▸ positiveAddition pos _))

private theorem rawZero (h : List (Step A B W)) (f : A → W) (a : A) (z : f a = 0) :
    raw f h a = 0 := by
  induction h generalizing f with
  | nil => exact z
  | cons e t ih =>
    change raw (fun i => f i * e.1.weight i e.2) t a = 0
    exact ih _ ((congrArg (· * e.1.weight a e.2) z).trans (Weights.zeroMul _))

/-- First null signal forces the full history mass to remain zero. -/
theorem firstNullAbsorbs (p : Law A W) (e : Step A B W) (tail : List (Step A B W))
    (z : (push p e.1).mass e.2 = 0) : retainedMass p (e :: tail) = 0 := by
  unfold retainedMass
  calc
    _ = total p.support (fun _ => (0 : W)) := by
      apply sumCongr
      intro a inSupport
      change raw (jointNumerator p e.1 e.2) tail a = 0
      exact rawZero _ _ _ (summandZero p.support (jointNumerator p e.1 e.2) z inSupport)
    _ = 0 := sumZero _

/-- A fully supported history determines a normalized finite posterior directly
from the original prior and the recorded likelihoods. No null-row choice. -/
def posteriorHistory (p : Law A W) (h : List (Step A B W))
    (positive : 0 < retainedMass p h) : Law A W where
  support := p.support
  distinct := p.distinct
  mass := raw p.mass h
  offSupport := fun a => (p.offSupport a).elim Or.inl (fun z => Or.inr (rawZero h _ a z))
  scale := retainedMass p h
  positive := positive
  normalized := rfl

/-- Actual sequence of existing finite posterior updates, with no arbitrary
transition relation that could stipulate the terminal output. -/
inductive Replay : Law A W → List (Step A B W) → Law A W → Prop
  | nil (p : Law A W) : Replay p [] p
  | cons (p : Law A W) (e : Step A B W) (t : List (Step A B W)) (q : Law A W)
      (hp : 0 < (push p e.1).mass e.2)
      (sub : Replay (posterior p e.1 e.2 hp) t q) : Replay p (e :: t) q

theorem replayReading {p q : Law A W} {h : List (Step A B W)} (replayed : Replay p h q) :
    (q.support = p.support) ∧ (q.scale = retainedMass p h) ∧
      ∀ a, q.mass a = raw p.mass h a := by
  induction replayed with
  | nil p => exact ⟨rfl,p.normalized.symm,fun _ => rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

/-- Terminal positivity derives every positive update required for replay;
an absent first stage cannot be repaired by a later reading. -/
theorem replayExists (p : Law A W) (h : List (Step A B W)) (hp : 0 < retainedMass p h) :
    ∃ q, Replay p h q ∧ ∀ a, Ratio.Equivalent (q.atPoint a) ((posteriorHistory p h hp).atPoint a) := by
  have existence : ∃ q, Replay p h q := by
    induction h generalizing p with
    | nil => exact ⟨p,.nil p⟩
    | cons e t ih =>
      rcases Weights.zeroOrPositive ((push p e.1).mass e.2) with hz | hpos
      · exact False.elim (Weights.irrefl _ ((firstNullAbsorbs p e t hz) ▸ hp))
      · obtain ⟨q,proof⟩ := ih (posterior p e.1 e.2 hpos) hp
        exact ⟨q,.cons p e t q hpos proof⟩
  obtain ⟨q,r⟩ := existence
  refine ⟨q,r,fun a => ?_⟩
  have rd := replayReading r
  change q.mass a * retainedMass p h = raw p.mass h a * q.scale
  rw [rd.2.1,rd.2.2 a]

theorem replayIffPositive (p : Law A W) (h : List (Step A B W)) :
    (∃ q, Replay p h q) ↔ 0 < retainedMass p h := by
  constructor
  · intro r
    obtain ⟨q,v⟩ := r
    exact (replayReading v).2.1 ▸ q.positive
  · intro hp
    obtain ⟨q,r,_⟩ := replayExists p h hp
    exact ⟨q,r⟩


/-- The joint likelihood is computed from the recorded conditional channels;
it is not an independent parameter threaded into the update. -/
theorem rawProduct (f : A → W) (h : List (Step A B W)) (a : A) :
    raw f h a = f a * productOf h (fun e => e.1.weight a e.2) := by
  induction h generalizing f with
  | nil =>
    show f a = f a * 1
    exact ((Weights.mulComm _ _).trans (Weights.oneMul _)).symm
  | cons e t ih =>
    change raw (fun i => f i * e.1.weight i e.2) t a =
      f a * (e.1.weight a e.2 * productOf t (fun k => k.1.weight a k.2))
    rw [ih, Weights.mulAssoc]

def denominator (p : Law A W) : List (Step A B W) → W
  | [] => p.scale
  | e :: t => e.1.scale * denominator p t

theorem denominatorPositive (p : Law A W) (h : List (Step A B W)) :
    0 < denominator p h := by
  induction h with
  | nil => exact p.positive
  | cons e _ ih => exact positiveProduct e.1.positive ih

def historyEvidence (p : Law A W) (h : List (Step A B W)) : Ratio W :=
  ⟨retainedMass p h, denominator p h, denominatorPositive p h⟩

def historyJoint (p : Law A W) (h : List (Step A B W)) (a : A) : Ratio W :=
  ⟨raw p.mass h a, denominator p h, denominatorPositive p h⟩

/-- The history rectangle identities use the same original prior and the
same retained marginal. They do not assume a joint-update oracle. -/
def HistoryCompatible (p : Law A W) (h : List (Step A B W)) (q : A → Ratio W) : Prop :=
  ∀ a, Ratio.Equivalent (Ratio.product (q a) (historyEvidence p h)) (historyJoint p h a)

private theorem cancelRight {x y c : W} (hc : 0 < c) (e : x*c = y*c) : x = y := by
  have e' := (Weights.mulComm c x).trans (e.trans (Weights.mulComm y c))
  rcases Weights.trichotomy x y with lt | same | gt
  · have bad := Weights.mulStrict hc lt
    rw [e'] at bad
    exact False.elim (Weights.irrefl _ bad)
  · exact same
  · have bad := Weights.mulStrict hc gt
    rw [e'] at bad
    exact False.elim (Weights.irrefl _ bad)

/-- Pointwise complete characterization: no chosen representative, and no
claim that a posterior is determined at null observations. -/
theorem historyDetermined (p : Law A W) (h : List (Step A B W)) (hp : 0 < retainedMass p h) (q : A → Ratio W) :
    HistoryCompatible p h q ↔ ∀ a, Ratio.Equivalent (q a) ((posteriorHistory p h hp).atPoint a) := by
  constructor
  · intro comp a
    have e : ((q a).num * retainedMass p h) * denominator p h =
        raw p.mass h a * ((q a).den * denominator p h) := comp a
    rw [← Weights.mulAssoc] at e
    exact cancelRight (denominatorPositive p h) e
  · intro comp a
    have e : (q a).num * retainedMass p h = raw p.mass h a * (q a).den := comp a
    change ((q a).num * retainedMass p h) * denominator p h =
        raw p.mass h a * ((q a).den * denominator p h)
    rw [e, Weights.mulAssoc]

theorem historyNullUndetermined (p : Law A W) (h : List (Step A B W)) (hz : retainedMass p h = 0)
    (q : A → Ratio W) : HistoryCompatible p h q := by
  intro a
  have zero : raw p.mass h a = 0 := (p.offSupport a).elim
    (summandZero p.support (raw p.mass h) hz) (rawZero h p.mass a)
  change (((q a).num * retainedMass p h) * denominator p h =
      raw p.mass h a * ((q a).den * denominator p h))
  rw [hz, zero, Weights.mulComm (q a).num, Weights.zeroMul, Weights.zeroMul, Weights.zeroMul]

theorem exactHistory (p : Law A W) (h : List (Step A B W)) :
    (retainedMass p h = 0 ∧ ∀ q, HistoryCompatible p h q) ∨
    (∃ _hp : 0 < retainedMass p h, ∃ q : Law A W,
      Replay p h q ∧ HistoryCompatible p h q.atPoint ∧
      ∀ alt : A → Ratio W, HistoryCompatible p h alt ↔
        ∀ a, Ratio.Equivalent (alt a) (q.atPoint a)) := by
  rcases Weights.zeroOrPositive (retainedMass p h) with hz | hp
  · exact Or.inl ⟨hz, historyNullUndetermined p h hz⟩
  · obtain ⟨q,r, readings⟩ := replayExists p h hp
    have equiv := historyDetermined p h hp
    refine Or.inr ⟨hp,q,r,(equiv q.atPoint).mpr readings,fun alt => ?_⟩
    exact ⟨fun valid a => Ratio.equivalent_trans ((equiv alt).mp valid a) (Ratio.equivalent_symm (readings a)),
      fun agreed => (equiv alt).mpr (fun a => Ratio.equivalent_trans (agreed a) (readings a))⟩

#print axioms firstNullAbsorbs
#print axioms replayExists
#print axioms replayIffPositive
#print axioms rawProduct
#print axioms historyDetermined
#print axioms historyNullUndetermined
#print axioms exactHistory

end Edition.ChannelHistory
