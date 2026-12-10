import Edition.Channel

set_option genInjectivity false

namespace Edition.FiniteBayes

open Edition.Channel

universe u v w x y
variable {W : Type u} [Weights W] {A : Type v} {B : Type w} {C : Type x} {D : Type y}

def total (xs : List A) (f : A → W) : W :=
  match xs with
  | [] => 0
  | a::tail => f a + total tail f

private theorem zeroRight (a : W) : a+0=a := (Weights.addComm _ _).trans (Weights.zeroAdd _)
private theorem mulZero (a : W) : a*0=0 := (Weights.mulComm _ _).trans (Weights.zeroMul _)
private theorem mulOne (a : W) : a*1=a := (Weights.mulComm _ _).trans (Weights.oneMul _)
private theorem rd (a b c : W) : (a+b)*c=a*c+b*c := by
  rw [Weights.mulComm (a+b) c, Weights.distribute, Weights.mulComm c a, Weights.mulComm c b]

private theorem sumMap {f g : A → W} (xs : List A) (e : ∀ i, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih => exact (congrArg (fun t => t+total as f) (e a)).trans (congrArg (fun t => g a+t) ih)

private theorem sumZero (xs : List A) : total xs (fun _ => (0 : W)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => exact (Weights.zeroAdd _).trans ih

private theorem sumAdd (xs : List A) (f g : A → W) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => exact (Weights.zeroAdd _).symm
  | cons a as ih =>
    change (f a+g a)+total as _ = (f a+total as f)+(g a+total as g)
    rw [ih, Weights.addAssoc, ← Weights.addAssoc (g a), Weights.addComm (g a) (total as f),
      Weights.addAssoc (total as f), ← Weights.addAssoc (f a)]

private theorem sumLeft (xs : List A) (c : W) (f : A → W) :
    total xs (fun i => c*f i)=c*total xs f := by
  induction xs with
  | nil => exact (mulZero _).symm
  | cons a as ih => exact (congrArg (fun t => c*f a+t) ih).trans (Weights.distribute _ _ _).symm

private theorem sumRight (xs : List A) (c : W) (f : A → W) :
    total xs (fun i => f i*c)=total xs f*c := by
  rw [sumMap xs (fun i => Weights.mulComm (f i) c), sumLeft, Weights.mulComm c]

private theorem sumSwap (xs : List A) (ys : List B) (f : A → B → W) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sumZero ys).symm
  | cons a as ih =>
    change total ys (f a) + total as _ = total ys (fun j => f a j + total as (fun i => f i j))
    rw [ih, sumAdd]

private theorem positiveLeft {a : W} (ha : 0 < a) (b : W) : 0 < a+b := by
  rcases Weights.zeroOrPositive b with rfl | hb
  · rw [zeroRight]; exact ha
  · have h := Weights.addStrict a hb
    rw [zeroRight] at h
    exact Weights.trans ha h

private theorem zeroParts {a b : W} (e : a+b=0) : a=0 ∧ b=0 := by
  constructor
  · rcases Weights.zeroOrPositive a with h | h
    · exact h
    · exact (Weights.irrefl _ (e ▸ positiveLeft h b)).elim
  · rcases Weights.zeroOrPositive b with h | h
    · exact h
    · have ez := (Weights.addComm b a).trans e
      exact (Weights.irrefl _ (ez ▸ positiveLeft h a)).elim

private theorem summandZero (xs : List A) (f : A → W) (z : total xs f = 0) {i : A}
    (mem : i ∈ xs) : f i = 0 := by
  induction xs with
  | nil => cases mem
  | cons a as ih =>
    obtain ⟨za,zs⟩ := zeroParts z
    cases mem with
    | head => exact za
    | tail _ m => exact ih zs m

private theorem cancelRight {a b c : W} (hc : 0 < c) (e : a*c=b*c) : a=b := by
  have e' := (Weights.mulComm c a).trans (e.trans (Weights.mulComm b c))
  rcases Weights.trichotomy a b with h | h | h
  · have bad := Weights.mulStrict hc h
    rw [e'] at bad
    exact (Weights.irrefl _ bad).elim
  · exact h
  · have bad := Weights.mulStrict hc h
    rw [e'] at bad
    exact (Weights.irrefl _ bad).elim

/-- The ambient type may be infinite. Only the finite enumerated support
contributes to the mass. Repetitions are excluded. -/
structure Law (A : Type v) (W : Type u) [Weights W] where
  support : List A
  distinct : support.Nodup
  mass : A → W
  offSupport : ∀ i, i ∈ support ∨ mass i = 0
  scale : W
  positive : 0 < scale
  normalized : total support mass = scale

def Law.atPoint (p : Law A W) (i : A) : Ratio W := ⟨p.mass i,p.scale,p.positive⟩

/-- A finite output support and common positive row denominator.
Different input states can have different probability vectors. -/
structure Kernel (A : Type v) (B : Type w) (W : Type u) [Weights W] where
  support : List B
  distinct : support.Nodup
  weight : A → B → W
  offSupport : ∀ a b, b ∈ support ∨ weight a b = 0
  scale : W
  positive : 0 < scale
  normalized : ∀ a, total support (weight a) = scale

def Kernel.atPoint (k : Kernel A B W) (a : A) (b : B) : Ratio W := ⟨k.weight a b,k.scale,k.positive⟩

def marginal (xs : List A) (p : A → W) (k : A → B → W) (b : B) : W :=
  total xs (fun a => p a * k a b)

theorem total_marginal (xs : List A) (p : A → W) (k : Kernel A B W) :
    total k.support (marginal xs p k.weight) = total xs p * k.scale := by
  change total k.support (fun b => total xs (fun a => p a*k.weight a b)) = _
  rw [sumSwap]
  calc
    _ = total xs (fun a => p a*k.scale) := sumMap xs (fun a =>
      (sumLeft k.support (p a) (k.weight a)).trans (congrArg (fun t => p a*t) (k.normalized a)))
    _ = _ := sumRight _ _ _

private theorem finiteOff (xs : List A) (p : A → W) (k : Kernel A B W) (b : B) :
    b ∈ k.support ∨ marginal xs p k.weight b = 0 := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons a as ih =>
    rcases k.offSupport a b with m | z
    · exact Or.inl m
    · rcases ih with m | z'
      · exact Or.inl m
      · right
        change p a*k.weight a b + marginal as p k.weight b = 0
        rw [z, z', mulZero, zeroRight]

def push (p : Law A W) (k : Kernel A B W) : Law B W where
  support := k.support
  distinct := k.distinct
  mass := marginal p.support p.mass k.weight
  offSupport := finiteOff _ _ _
  scale := p.scale*k.scale
  positive := positiveProduct p.positive k.positive
  normalized := (total_marginal _ _ _).trans (congrArg (· * k.scale) p.normalized)

def compose (k : Kernel A B W) (l : Kernel B C W) : Kernel A C W where
  support := l.support
  distinct := l.distinct
  weight := fun a => marginal k.support (k.weight a) l.weight
  offSupport := fun _ => finiteOff _ _ _
  scale := k.scale*l.scale
  positive := positiveProduct k.positive l.positive
  normalized := fun a => (total_marginal _ _ _).trans (congrArg (· * l.scale) (k.normalized a))

theorem marginal_compose (xs : List A) (p : A → W) (k : Kernel A B W) (l : Kernel B C W) (c : C) :
    marginal k.support (marginal xs p k.weight) l.weight c = marginal xs p (compose k l).weight c := by
  unfold marginal
  calc
    _ = total k.support (fun b => total xs (fun a => (p a*k.weight a b)*l.weight b c)) :=
      sumMap _ (fun b => (sumRight xs (l.weight b c) (fun a => p a*k.weight a b)).symm)
    _ = _ := sumSwap _ _ _
    _ = total xs (fun a => p a*total k.support (fun b => k.weight a b*l.weight b c)) := by
      apply sumMap
      intro a
      exact (sumMap _ (fun b => Weights.mulAssoc (p a) (k.weight a b) (l.weight b c))).trans
        (sumLeft _ _ _)

theorem compose_assoc (k : Kernel A B W) (l : Kernel B C W) (m : Kernel C D W) (a : A) (d : D) :
    Ratio.Equivalent ((compose (compose k l) m).atPoint a d) ((compose k (compose l m)).atPoint a d) := by
  change marginal l.support (marginal k.support (k.weight a) l.weight) m.weight d *
    (k.scale*(l.scale*m.scale)) = marginal k.support (k.weight a) (compose l m).weight d *
    ((k.scale*l.scale)*m.scale)
  rw [marginal_compose, Weights.mulAssoc]

def jointNumerator (p : Law A W) (k : Kernel A B W) (s : B) (a : A) : W := p.mass a*k.weight a s

def jointPoint (p : Law A W) (k : Kernel A B W) (s : B) (a : A) : Ratio W :=
  ⟨jointNumerator p k s a, p.scale*k.scale, positiveProduct p.positive k.positive⟩

def posterior (p : Law A W) (k : Kernel A B W) (s : B) (hs : 0 < (push p k).mass s) : Law A W where
  support := p.support
  distinct := p.distinct
  mass := jointNumerator p k s
  offSupport := fun a => (p.offSupport a).elim Or.inl (fun z => Or.inr
    ((congrArg (· * k.weight a s) z).trans (Weights.zeroMul _)))
  scale := (push p k).mass s
  positive := hs
  normalized := rfl

/-- Pointwise Bayes' rectangle equations retain the actual predictive and
joint masses, including their common denominator. -/
def Compatible (p : Law A W) (k : Kernel A B W) (s : B) (q : A → Ratio W) : Prop :=
  ∀ a, Ratio.Equivalent (Ratio.product (q a) ((push p k).atPoint s)) (jointPoint p k s a)

private theorem rectangleEquation (p : Law A W) (k : Kernel A B W) (s : B) (q : A → Ratio W) (a : A) :
    Ratio.Equivalent (Ratio.product (q a) ((push p k).atPoint s)) (jointPoint p k s a) ↔
    (q a).num*(push p k).mass s = jointNumerator p k s a*(q a).den := by
  let d := p.scale*k.scale
  change (((q a).num*(push p k).mass s)*d = jointNumerator p k s a*((q a).den*d)) ↔ _
  rw [← Weights.mulAssoc (jointNumerator p k s a)]
  exact ⟨cancelRight (positiveProduct p.positive k.positive), fun e => congrArg (· * d) e⟩

theorem finite_channel_update (p : Law A W) (k : Kernel A B W) (s : B)
    (hs : 0 < (push p k).mass s) :
    (total (posterior p k s hs).support (posterior p k s hs).mass = (posterior p k s hs).scale) ∧
    Compatible p k s (posterior p k s hs).atPoint ∧
    ∀ q : A → Ratio W, Compatible p k s q ↔ ∀ a, Ratio.Equivalent (q a) ((posterior p k s hs).atPoint a) := by
  refine ⟨(posterior p k s hs).normalized, fun a => (rectangleEquation _ _ _ _ a).mpr rfl,?_⟩
  intro q
  exact ⟨fun e a => (rectangleEquation _ _ _ _ _).mp (e a),
    fun e a => (rectangleEquation _ _ _ _ _).mpr (e a)⟩

theorem null_signal_not_identified (p : Law A W) (k : Kernel A B W) (s : B)
    (hs : (push p k).mass s=0) (q : A → Ratio W) : Compatible p k s q := by
  intro a
  apply (rectangleEquation _ _ _ _ _).mpr
  have z : jointNumerator p k s a=0 := by
    rcases p.offSupport a with mem | off
    · exact summandZero p.support (jointNumerator p k s) hs mem
    · exact (congrArg (· * k.weight a s) off).trans (Weights.zeroMul _)
  rw [hs,z,mulZero,Weights.zeroMul]

theorem alternatives {J : Type y} (prior : J → Law A W) (channel : J → Kernel A B W) (s : B) (j : J) :
    ((push (prior j) (channel j)).mass s=0 ∧ ∀ q, Compatible (prior j) (channel j) s q) ∨
    (∃ hs : 0 < (push (prior j) (channel j)).mass s,
      ∀ q, Compatible (prior j) (channel j) s q ↔
        ∀ a, Ratio.Equivalent (q a) ((posterior (prior j) (channel j) s hs).atPoint a)) := by
  rcases Weights.zeroOrPositive ((push (prior j) (channel j)).mass s) with z | pos
  · exact Or.inl ⟨z,null_signal_not_identified _ _ _ z⟩
  · exact Or.inr ⟨pos,(finite_channel_update _ _ _ pos).2.2⟩

/-- The entire observation may be a data vector. Dependence within it is
specified by the supplied likelihood at that one observation. -/
theorem learned_predictive (p : Law A W) (k : Kernel A B W) (s : B) (hs : 0 < (push p k).mass s)
    (predict : Kernel A C W) :
    let law := push (posterior p k s hs) predict
    total law.support law.mass = law.scale ∧ ∀ t,
    Ratio.Equivalent (law.atPoint t)
      ⟨total p.support (fun a => (p.mass a*k.weight a s)*predict.weight a t),
        (push p k).mass s*predict.scale, positiveProduct hs predict.positive⟩ := by
  exact ⟨(push (posterior p k s hs) predict).normalized,fun _ => rfl⟩

/-- Scalar form of the event-odds equation. The two intersections are
single shared readings and the three conditioning-event masses are explicit. -/
theorem event_odds (a b m am bm : W) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hbm : 0 < bm) :
    Ratio.Equivalent (Ratio.odds (⟨am,m,hm⟩ : Ratio W) ⟨bm,m,hm⟩ hbm)
      (Ratio.product (Ratio.odds (⟨am,a,ha⟩ : Ratio W) ⟨bm,b,hb⟩ hbm) ⟨a,b,hb⟩) := by
  let r : Ratio W := ⟨am,bm,hbm⟩
  apply Ratio.equivalent_trans (Ratio.equivalent_scale r m hm)
  apply Ratio.equivalent_symm
  change ((am*b)*a)*bm = am*((bm*a)*b)
  rw [Weights.mulAssoc am b a, Weights.mulAssoc bm a b, Weights.mulComm a b]
  exact Ratio.equivalent_scale r (b*a) (positiveProduct hb ha)

/-- Indicators can be used on any ambient type when the law has finite support. -/
def eventMass (p : Law A W) (e : A → Bool) : W :=
  total p.support (fun a => if e a then p.mass a else 0)

def meet (e f : A → Bool) (a : A) : Bool := e a && f a

theorem eventMass_comm (p : Law A W) (e f : A → Bool) : eventMass p (meet e f) = eventMass p (meet f e) := by
  apply sumMap
  intro a
  unfold meet
  cases e a <;> cases f a <;> rfl

def conditional (p : Law A W) (a b : A → Bool) (hb : 0 < eventMass p b) : Ratio W :=
  ⟨eventMass p (meet a b),eventMass p b,hb⟩

theorem finite_event_odds (p : Law A W) (a b m : A → Bool)
    (ha : 0 < eventMass p a) (hb : 0 < eventMass p b) (hm : 0 < eventMass p m)
    (hbm : 0 < eventMass p (meet b m)) :
    Ratio.Equivalent (Ratio.odds (conditional p a m hm) (conditional p b m hm) hbm)
      (Ratio.product
        (Ratio.odds (conditional p m a ha) (conditional p m b hb) (show 0 < eventMass p (meet m b) from (eventMass_comm p b m) ▸ hbm))
        ⟨eventMass p a,eventMass p b,hb⟩) := by
  change (eventMass p (meet a m)*eventMass p m)*((eventMass p (meet m b)*eventMass p a)*eventMass p b) =
    ((eventMass p (meet m a)*eventMass p b)*eventMass p a)*(eventMass p (meet b m)*eventMass p m)
  rw [eventMass_comm p m a, eventMass_comm p m b]
  exact event_odds _ _ _ _ _ ha hb hm hbm

private theorem boolDistinct : [false,true].Nodup := by
  apply List.Pairwise.cons
  · intro b mem
    cases mem with
    | head => exact Bool.false_ne_true
    | tail _ m => cases m
  · exact .cons (fun _ h => nomatch h) .nil

private def lotteryLaw (d : Nat) : Law Bool Nat where
  support := [false,true]
  distinct := boolDistinct
  mass := fun b => if b then 1 else d
  offSupport := fun b => Or.inl (by cases b with
    | false => exact .head _
    | true => exact .tail _ (.head _))
  scale := d+1
  positive := Nat.zero_lt_succ _
  normalized := rfl

/-- One counter-outcome has unit mass. The majority has d units when
the threshold is presented with denominator d. -/
theorem lottery (r : Ratio Nat) (h : Ratio.Below r (⟨1,1,Nat.zero_lt_one⟩ : Ratio Nat)) :
    ∃ w : Law Bool Nat, Ratio.Below r (w.atPoint false) ∧ 0 < w.mass true := by
  change r.num*1 < 1*r.den at h
  rw [Nat.mul_one,Nat.one_mul] at h
  refine ⟨lotteryLaw r.den,?_,Nat.zero_lt_one⟩
  change r.num*(r.den+1) < r.den*r.den
  rw [Nat.mul_succ]
  have step := Nat.add_lt_add_left h (r.num*r.den)
  have bound := Nat.mul_le_mul_right r.den h
  rw [Nat.succ_mul] at bound
  exact Nat.lt_of_lt_of_le step bound

/-- The event and the all-correct event can differ. This recursion sums
the product law on every binary success/failure branch. -/
structure Hop (W : Type u) [Weights W] where
  good : W
  bad : W
  positive : 0 < good+bad

def pathEvent : List (Hop W) → (List Bool → Bool) → W
  | [], e => if e [] then 1 else 0
  | r::rs, e => r.good*pathEvent rs (fun path => e (true::path)) +
      r.bad*pathEvent rs (fun path => e (false::path))

def productOf (xs : List A) (f : A → W) : W :=
  match xs with
  | [] => 1
  | i::is => f i*productOf is f

private theorem productPositive (xs : List A) (f : A → W) (pos : ∀ i, 0 < f i) :
    0 < productOf xs f := by
  induction xs with
  | nil => exact Weights.zeroOne
  | cons i is ih => exact positiveProduct (pos i) ih

theorem path_normalized (xs : List (Hop W)) :
    pathEvent xs (fun _ => true) = productOf xs (fun r => r.good+r.bad) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change r.good*pathEvent rs (fun _ => true) + r.bad*pathEvent rs (fun _ => true) =
      (r.good+r.bad)*productOf rs _
    rw [ih,rd]

private theorem impossiblePath (xs : List (Hop W)) : pathEvent xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change r.good*pathEvent rs (fun _ => false)+r.bad*pathEvent rs (fun _ => false) = 0
    rw [ih,mulZero,mulZero,zeroRight]

def allGood : List Bool → Bool
  | [] => true
  | true::remaining => allGood remaining
  | false::_ => false

theorem all_good_mass (xs : List (Hop W)) : pathEvent xs allGood = productOf xs Hop.good := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change r.good*pathEvent rs allGood+r.bad*pathEvent rs (fun _ => false) = r.good*productOf rs Hop.good
    rw [impossiblePath,mulZero,zeroRight,ih]

def fidelityProduct : List (Hop W) → Ratio W
  | [] => ⟨1,1,Weights.zeroOne⟩
  | r::rs => Ratio.product ⟨r.good,r.good+r.bad,r.positive⟩ (fidelityProduct rs)

theorem independent_path (xs : List (Hop W)) :
    Ratio.Equivalent
      ⟨pathEvent xs allGood,productOf xs (fun r => r.good+r.bad),productPositive xs _ Hop.positive⟩
      (fidelityProduct xs) := by
  have coords : (fidelityProduct xs).num=productOf xs Hop.good ∧
      (fidelityProduct xs).den=productOf xs (fun r => r.good+r.bad) := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons r rs ih => exact ⟨congrArg (r.good * ·) ih.1,congrArg ((r.good+r.bad) * ·) ih.2⟩
  change pathEvent xs allGood*(fidelityProduct xs).den = (fidelityProduct xs).num*productOf xs _
  rw [coords.1,coords.2,all_good_mass]

private theorem mulSwap (a b c : W) : (a*b)*c=(a*c)*b := by
  rw [Weights.mulAssoc a b c, Weights.mulComm b c, ← Weights.mulAssoc a c b]

private theorem associativeFlip (a b c : W) : a*(b*c)=b*(a*c) := by
  rw [← Weights.mulAssoc, Weights.mulComm a b, Weights.mulAssoc]

/-- A genuine finite sum of independent fraction presentations. -/
def ratioAdd (r s : Ratio W) : Ratio W :=
  ⟨r.num*s.den+s.num*r.den, r.den*s.den, positiveProduct r.denPositive s.denPositive⟩

def ratioTotal (xs : List A) (f : A → Ratio W) : Ratio W :=
  match xs with
  | [] => ⟨0,1,Weights.zeroOne⟩
  | a::as => ratioAdd (f a) (ratioTotal as f)

private theorem readCommon (xs : List A) (f : A → Ratio W) (d : W) (hd : 0 < d) (weight : A → W)
    (reads : ∀ a, a ∈ xs → Ratio.Equivalent (f a) ⟨weight a,d,hd⟩) :
    Ratio.Equivalent (ratioTotal xs f) ⟨total xs weight,d,hd⟩ := by
  induction xs with
  | nil => change 0*d=(0:W)*1; rw [Weights.zeroMul,Weights.zeroMul]
  | cons a as ih =>
    let t := ratioTotal as f
    have he : (f a).num*d=weight a*(f a).den := reads a (.head _)
    have ht : t.num*d=total as weight*t.den := ih (fun b hb => reads b (.tail _ hb))
    change ((f a).num*t.den+t.num*(f a).den)*d=(weight a+total as weight)*((f a).den*t.den)
    rw [rd, mulSwap (f a).num t.den d, he, mulSwap t.num (f a).den d, ht,
      Weights.mulAssoc (weight a), Weights.mulAssoc (total as weight),
      Weights.mulComm t.den (f a).den, rd]

/-- All entries can be put over the product denominator, without division or a
chosen reduced presentation. A finite input enumeration is sufficient here. -/
def factor [DecidableEq A] (xs : List A) (scale : A → W) (a : A) : W :=
  match xs with
  | [] => 1
  | b::bs => if a=b then productOf bs scale else scale b*factor bs scale a

private theorem factor_eq [DecidableEq A] (xs : List A) (scale : A → W) (a : A) (mem : a ∈ xs) :
    scale a*factor xs scale a = productOf xs scale := by
  induction xs with
  | nil => cases mem
  | cons b bs ih =>
    change scale a*(if a=b then productOf bs scale else scale b*factor bs scale a) = scale b*productOf bs scale
    by_cases e : a=b
    · rw [ite_eq_left e,e]
    · rw [ite_eq_right e,associativeFlip, ih (by cases mem with
        | head => exact (e rfl).elim
        | tail _ t => exact t)]

private theorem clearedReading [DecidableEq A] (xs : List A) (f : A → Ratio W) (a : A) (mem : a ∈ xs) :
    Ratio.Equivalent (f a)
      ⟨(f a).num*factor xs (fun b => (f b).den) a,productOf xs (fun b => (f b).den),
        productPositive _ _ (fun b => (f b).denPositive)⟩ := by
  change (f a).num*productOf xs (fun b => (f b).den) = ((f a).num*_)*(f a).den
  rw [← factor_eq xs (fun b => (f b).den) a mem, mulSwap (f a).num, Weights.mulAssoc]

/-- Construct a finite-support law from normalized rational inputs, even
when each point uses its own denominator. The output support is retained. -/
def lawOfRatios [DecidableEq A] (xs : List A) (distinct : xs.Nodup) (f : A → Ratio W)
    (off : ∀ a, a ∈ xs ∨ (f a).num=0)
    (norm : Ratio.Equivalent (ratioTotal xs f) ⟨1,1,Weights.zeroOne⟩) : Law A W where
  support := xs
  distinct := distinct
  mass := fun a => (f a).num*factor xs (fun b => (f b).den) a
  offSupport := fun a => (off a).elim Or.inl (fun z => Or.inr
    ((congrArg (· * _) z).trans (Weights.zeroMul _)))
  scale := productOf xs (fun a => (f a).den)
  positive := productPositive xs _ (fun a => (f a).denPositive)
  normalized := by
    have reads := readCommon xs f _ (productPositive xs (fun a => (f a).den) (fun a => (f a).denPositive))
      (fun a => (f a).num*factor xs (fun b => (f b).den) a) (fun a mem => clearedReading xs f a mem)
    have target := Ratio.equivalent_trans (Ratio.equivalent_symm reads) norm
    change total xs _ * 1 = 1*productOf xs _ at target
    rw [mulOne,Weights.oneMul] at target
    exact target

theorem lawOfRatios_reads [DecidableEq A] (xs : List A) (distinct : xs.Nodup) (f : A → Ratio W)
    (off : ∀ a, a ∈ xs ∨ (f a).num=0)
    (norm : Ratio.Equivalent (ratioTotal xs f) ⟨1,1,Weights.zeroOne⟩) (a : A) :
    Ratio.Equivalent (f a) ((lawOfRatios xs distinct f off norm).atPoint a) := by
  rcases off a with mem | z
  · exact clearedReading _ _ _ mem
  · change (f a).num*_ = ((f a).num*_)*_
    rw [z,Weights.zeroMul,Weights.zeroMul,Weights.zeroMul]

/-- Put different row denominators over a common scale using a supplied
finite enumeration of input indices. No equality on laws is required. -/
def kernelOfRows [DecidableEq A] (inputs : List A) (cover : ∀ a, a ∈ inputs)
    (ys : List B) (distinct : ys.Nodup) (row : A → Law B W) (sameSupport : ∀ a, (row a).support=ys) :
    Kernel A B W where
  support := ys
  distinct := distinct
  weight := fun a b => (row a).mass b*factor inputs (fun x => (row x).scale) a
  offSupport := by
    intro a b
    rcases (row a).offSupport b with h | z
    · exact Or.inl (sameSupport a ▸ h)
    · exact Or.inr ((congrArg (· * _) z).trans (Weights.zeroMul _))
  scale := productOf inputs (fun a => (row a).scale)
  positive := productPositive _ _ (fun a => (row a).positive)
  normalized := by
    intro a
    rw [sumRight, ← sameSupport a, (row a).normalized]
    exact factor_eq inputs (fun x => (row x).scale) a (cover a)

theorem kernelOfRows_reads [DecidableEq A] (inputs : List A) (cover : ∀ a, a ∈ inputs)
    (ys : List B) (distinct : ys.Nodup) (row : A → Law B W) (sameSupport : ∀ a, (row a).support=ys)
    (a : A) (b : B) :
    Ratio.Equivalent ((row a).atPoint b) ((kernelOfRows inputs cover ys distinct row sameSupport).atPoint a b) := by
  change (row a).mass b*productOf inputs (fun x => (row x).scale) = ((row a).mass b*_)*(row a).scale
  rw [← factor_eq inputs (fun x => (row x).scale) a (cover a), mulSwap ((row a).mass b), Weights.mulAssoc]

/-- A finite matrix of normalized rational rows may use a different
denominator at every cell. The constructed kernel reads back each entry. -/
theorem finite_kernel_representation [DecidableEq A] [DecidableEq B] (xs : List A) (cover : ∀ a, a ∈ xs)
    (ys : List B) (distinct : ys.Nodup) (f : A → B → Ratio W)
    (off : ∀ a b, b ∈ ys ∨ (f a b).num=0)
    (norm : ∀ a, Ratio.Equivalent (ratioTotal ys (f a)) ⟨1,1,Weights.zeroOne⟩) :
    ∃ k : Kernel A B W, ∀ a b, Ratio.Equivalent (f a b) (k.atPoint a b) := by
  let row := fun a => lawOfRatios ys distinct (f a) (off a) (norm a)
  refine ⟨kernelOfRows xs cover ys distinct row (fun _ => rfl),fun a b => ?_⟩
  exact Ratio.equivalent_trans (lawOfRatios_reads _ _ _ _ _ _) (kernelOfRows_reads _ _ _ _ row _ a b)

theorem push_reading (p : Law A W) (k : Kernel A B W) (b : B) :
    Ratio.Equivalent (ratioTotal p.support (fun a => Ratio.product (p.atPoint a) (k.atPoint a b)))
      ((push p k).atPoint b) :=
  readCommon _ _ _ (positiveProduct p.positive k.positive) _ (fun _ _ => rfl)

theorem composition_reading (k : Kernel A B W) (l : Kernel B C W) (a : A) (c : C) :
    Ratio.Equivalent (ratioTotal k.support (fun b => Ratio.product (k.atPoint a b) (l.atPoint b c)))
      ((compose k l).atPoint a c) :=
  readCommon _ _ _ (positiveProduct k.positive l.positive) _ (fun _ _ => rfl)

private theorem posOfNe {a : W} (h : a ≠ 0) : 0 < a :=
  (Weights.zeroOrPositive a).elim (fun e => (h e).elim) id

/-- On null observations a chosen total version uses the original prior. -/
def posteriorRow [DecidableEq W] (p : Law A W) (k : Kernel A B W) (s : B) : Law A W :=
  if h : (push p k).mass s=0 then p else posterior p k s (posOfNe h)

theorem posteriorRow_supported [DecidableEq W] (p : Law A W) (k : Kernel A B W) (s : B)
    (hs : 0 < (push p k).mass s) : posteriorRow p k s = posterior p k s hs := by
  apply dite_eq_right
  intro z
  exact Weights.irrefl _ (z ▸ hs)

private theorem posteriorRow_support [DecidableEq W] (p : Law A W) (k : Kernel A B W) (s : B) :
    (posteriorRow p k s).support=p.support := by
  by_cases z : (push p k).mass s=0
  · rw [posteriorRow,dite_eq_left z]
  · rw [posteriorRow,dite_eq_right z]; rfl

private theorem posteriorRow_compatible [DecidableEq W] (p : Law A W) (k : Kernel A B W) (s : B) :
    Compatible p k s (posteriorRow p k s).atPoint := by
  rcases Weights.zeroOrPositive ((push p k).mass s) with z | hs
  · exact null_signal_not_identified p k s z _
  · rw [posteriorRow_supported p k s hs]
    exact (finite_channel_update p k s hs).2.1

/-- Construct the disintegration as one normalized finite kernel on *every*
data value. Identifiability of a row is claimed only at positive predictive
mass. The last reading is the actual Markov composite with the next channel. -/
theorem finite_learned_channel [DecidableEq B] [DecidableEq W] (p : Law A W) (k : Kernel A B W)
    (ys : List B) (cover : ∀ s, s ∈ ys) (predict : Kernel A C W) :
    ∃ post : Kernel B A W,
      (∀ s, Compatible p k s (post.atPoint s)) ∧
      (∀ alt : Kernel B A W, (∀ s, Compatible p k s (alt.atPoint s)) →
        ∀ s, 0 < (push p k).mass s → ∀ a, Ratio.Equivalent (alt.atPoint s a) (post.atPoint s a)) ∧
      (∀ s, total predict.support ((compose post predict).weight s) = (compose post predict).scale) ∧
      (∀ s t, Ratio.Equivalent (ratioTotal post.support
        (fun a => Ratio.product (post.atPoint s a) (predict.atPoint a t))) ((compose post predict).atPoint s t)) := by
  let rows := posteriorRow p k
  let post := kernelOfRows ys cover p.support p.distinct rows (posteriorRow_support p k)
  have reads : ∀ s a, Ratio.Equivalent ((rows s).atPoint a) (post.atPoint s a) :=
    kernelOfRows_reads _ _ _ _ rows (posteriorRow_support p k)
  refine ⟨post,?_,?_,(compose post predict).normalized,composition_reading _ _⟩
  · intro s a
    apply Ratio.equivalent_trans
      (Ratio.product_congr (Ratio.equivalent_symm (reads s a)) (Ratio.equivalent_refl _))
    exact posteriorRow_compatible p k s a
  · intro alt comp s hs a
    have same := ((finite_channel_update p k s hs).2.2 _).mp (comp s) a
    have point := reads s a
    change Ratio.Equivalent ((posteriorRow p k s).atPoint a) _ at point
    rw [posteriorRow_supported p k s hs] at point
    exact Ratio.equivalent_trans same point

/-- The mediant moves any split proper fraction toward certainty, preserving
a positive counter-outcome. A nonnegative cone with positive differences
supplies the split for every threshold below one. -/
theorem lottery_of_split (r : Ratio W) (gap : W) (hg : 0 < gap) (split : r.num+gap=r.den) :
    ∃ w : Law Bool W, Ratio.Below r (w.atPoint false) ∧ 0 < w.mass true := by
  let mass := fun b : Bool => if b then gap else r.num+1
  have ht : r.num+1+gap=r.den+1 := by
    rw [Weights.addAssoc,Weights.addComm (1:W) gap,← Weights.addAssoc,split]
  let law : Law Bool W := {
    support := [false,true], distinct := boolDistinct, mass := mass,
    offSupport := fun b => Or.inl (by cases b with
      | false => exact .head _
      | true => exact .tail _ (.head _)),
    scale := r.den+1, positive := positiveLeft r.denPositive 1,
    normalized := by change r.num+1+(gap+0)=r.den+1; rw [zeroRight,ht] }
  refine ⟨law,?_,hg⟩
  change r.num*(r.den+1)<(r.num+1)*r.den
  rw [Weights.distribute,rd,mulOne,Weights.oneMul]
  have h := Weights.addStrict r.num hg
  rw [zeroRight,split] at h
  exact Weights.addStrict _ h

/-- The odds algebra also applies to event readouts on infinite spaces.
Extensionality is requested only of the supplied readout, pointwise on events.
This theorem constructs neither a measure nor an infinite sum. -/
theorem event_odds_on_predicates (mass : (A → Prop) → W)
    (ext : ∀ e f, (∀ i, e i ↔ f i) → mass e=mass f) (a b m : A → Prop)
    (ha : 0 < mass a) (hb : 0 < mass b) (hm : 0 < mass m)
    (hbm : 0 < mass (fun i => b i ∧ m i)) :
    ∃ hmb : 0 < mass (fun i => m i ∧ b i),
      Ratio.Equivalent (Ratio.odds (⟨mass (fun i => a i ∧ m i),mass m,hm⟩ : Ratio W)
        ⟨mass (fun i => b i ∧ m i),mass m,hm⟩ hbm)
      (Ratio.product (Ratio.odds (⟨mass (fun i => m i ∧ a i),mass a,ha⟩ : Ratio W)
        ⟨mass (fun i => m i ∧ b i),mass b,hb⟩ hmb) ⟨mass a,mass b,hb⟩) := by
  have swap (e f : A → Prop) : mass (fun i => e i ∧ f i)=mass (fun i => f i ∧ e i) :=
    ext _ _ (fun _ => ⟨And.symm,And.symm⟩)
  refine ⟨swap b m ▸ hbm,?_⟩
  change (_*_) * ((mass (fun i => m i ∧ b i)*_) * _) =
    ((mass (fun i => m i ∧ a i)*_) * _) * (_*_)
  rw [swap m a,swap m b]
  exact event_odds _ _ _ _ _ ha hb hm hbm

private def boolLaw (no yes : W) (h : 0 < no+yes) : Law Bool W where
  support := [false,true]
  distinct := boolDistinct
  mass := fun b => if b then yes else no
  offSupport := fun b => Or.inl (by cases b with
    | false => exact .head _
    | true => exact .tail _ (.head _))
  scale := no+yes
  positive := h
  normalized := congrArg (no+·) (zeroRight yes)

theorem distinct_null_posteriors (p : Law Bool W) (k : Kernel Bool B W) (s : B)
    (hs : (push p k).mass s=0) :
    ∃ q r : Law Bool W, Compatible p k s q.atPoint ∧ Compatible p k s r.atPoint ∧
      ¬ Ratio.Equivalent (q.atPoint false) (r.atPoint false) := by
  let q := boolLaw (1:W) 0 (positiveLeft Weights.zeroOne 0)
  let r := boolLaw (0:W) 1 (by rw [Weights.zeroAdd]; exact Weights.zeroOne)
  refine ⟨q,r,null_signal_not_identified _ _ _ hs _,null_signal_not_identified _ _ _ hs _,?_⟩
  intro e
  change (1:W)*(0+1)=0*(1+0) at e
  rw [Weights.zeroAdd,Weights.oneMul,Weights.zeroMul] at e
  have h : (0:W) < 1 := Weights.zeroOne
  rw [e] at h
  exact Weights.irrefl _ h

/-- The same normalized binary rows used by the trichotomy packet. -/
def ofBinaryChannel (c : BinaryChannel W) : Kernel Bool Bool W where
  support := [false,true]
  distinct := boolDistinct
  weight := fun alt token => if alt then (if token then c.falseHit else c.trueMiss)
      else (if token then c.hit else c.miss)
  offSupport := fun _ b => Or.inl (by cases b with
    | false => exact .head _
    | true => exact .tail _ (.head _))
  scale := c.hit+c.miss
  positive := positiveLeft c.hitPositive _
  normalized := by
    intro a
    cases a with
    | false => change c.miss+(c.hit+0)=c.hit+c.miss; rw [zeroRight,Weights.addComm]
    | true =>
      change c.trueMiss+(c.falseHit+0)=c.hit+c.miss
      rw [zeroRight,Weights.addComm c.trueMiss,c.sameTotal]

/-- A 3:1 observed likelihood and uniform prior give 3/4 on the first
hidden state. Predictive success then averages 1/3 and 2/3 to give 5/12. -/
theorem learned_example :
    let p := lotteryLaw 1
    let k := ofBinaryChannel (⟨3,1,1,3,by decide,by decide,by decide,by decide,rfl⟩ : BinaryChannel Nat)
    let next := ofBinaryChannel (⟨1,2,2,1,by decide,by decide,by decide,by decide,rfl⟩ : BinaryChannel Nat)
    ∃ hs : 0 < (push p k).mass true, Ratio.Equivalent ((posterior p k true hs).atPoint false)
      ⟨3,4,by decide⟩ ∧ Ratio.Equivalent ((push (posterior p k true hs) next).atPoint true)
      ⟨5,12,by decide⟩ := ⟨by decide, rfl, rfl⟩

/-- The sum of the normalized readings, including its denominator, is one. -/
theorem law_normalized (p : Law A W) : Ratio.Equivalent (ratioTotal p.support p.atPoint)
    (⟨1,1,Weights.zeroOne⟩ : Ratio W) := by
  apply Ratio.equivalent_trans (readCommon p.support p.atPoint p.scale p.positive p.mass (fun _ _ => rfl))
  change total p.support p.mass*1=1*p.scale
  rw [p.normalized,mulOne,Weights.oneMul]

/-- Pointwise compatibility gives equality on every finite union of selected
atoms. The arithmetic also covers separately counted repeated atoms. -/
theorem disintegration_events (p : Law A W) (k : Kernel A B W) (q : B → A → Ratio W)
    (comp : ∀ s, Compatible p k s (q s)) (selected : List (A × B)) :
    Ratio.Equivalent
      (ratioTotal selected (fun i => Ratio.product (q i.2 i.1) ((push p k).atPoint i.2)))
      (ratioTotal selected (fun i => jointPoint p k i.2 i.1)) := by
  have hd := positiveProduct p.positive k.positive
  let f := fun (i : A × B) => jointNumerator p k i.2 i.1
  have h := readCommon selected _ _ hd f (fun i _ => comp i.2 i.1)
  exact Ratio.equivalent_trans h (Ratio.equivalent_symm (readCommon selected _ _ hd f (fun _ _ => rfl)))

#print axioms law_normalized
#print axioms push_reading
#print axioms composition_reading
#print axioms compose_assoc
#print axioms finite_channel_update
#print axioms null_signal_not_identified
#print axioms distinct_null_posteriors
#print axioms alternatives
#print axioms finite_kernel_representation
#print axioms learned_predictive
#print axioms finite_learned_channel
#print axioms disintegration_events
#print axioms learned_example
#print axioms independent_path
#print axioms path_normalized
#print axioms lottery
#print axioms lottery_of_split
#print axioms event_odds
#print axioms finite_event_odds
#print axioms event_odds_on_predicates

end Edition.FiniteBayes
