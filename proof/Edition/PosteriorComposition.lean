import Edition.FiniteBayes

set_option genInjectivity false

namespace PosteriorComposition

open Edition.Channel
open Edition.FiniteBayes hiding posterior
open Edition.FiniteBayes (posterior)

universe u v w z
variable {W : Type u} [Weights W] {X : Type v} {S : Type w} {T : Type z}

private theorem rightDistribute (a b c : W) : (a+b)*c=a*c+b*c := by
  rw [Weights.mulComm (a+b) c, Weights.distribute, Weights.mulComm c a, Weights.mulComm c b]

private theorem mulSwap (a b c : W) : (a*b)*c=(a*c)*b := by
  rw [Weights.mulAssoc a b c, Weights.mulComm b c, ← Weights.mulAssoc a c b]

private theorem flip (a b c : W) : a*(b*c)=b*(a*c) := by
  rw [← Weights.mulAssoc,Weights.mulComm a b,Weights.mulAssoc]

private theorem exchange (a b c d : W) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [Weights.mulAssoc a b (c*d),flip b c d,← Weights.mulAssoc a c (b*d)]

private theorem sumMap (xs : List X) {f g : X → W} (h : ∀ x, x ∈ xs → f x=g x) :
    total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change f a+total as f=g a+total as g
    rw [h a (.head _),ih (fun x m => h x (.tail _ m))]

private theorem sumZero (xs : List X) : total xs (fun _ => (0:W))=0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact (Weights.zeroAdd _).trans ih

private theorem totalRight (xs : List X) (f : X → W) (c : W) :
    total xs (fun x => f x*c)=total xs f*c := by
  induction xs with
  | nil => exact (Weights.zeroMul _).symm
  | cons x xs ih => exact (congrArg ((f x*c)+·) ih).trans (rightDistribute _ _ _).symm

private theorem sumRead (xs : List X) (f : X → Ratio W) (mass : X → W) (d : W) (hd : 0<d)
    (point : ∀ x, x ∈ xs → Ratio.Equivalent (f x) ⟨mass x,d,hd⟩) :
    Ratio.Equivalent (ratioTotal xs f) ⟨total xs mass,d,hd⟩ := by
  induction xs with
  | nil => exact (Weights.zeroMul _).trans (Weights.zeroMul _).symm
  | cons a as ih =>
    let t := ratioTotal as f
    have he : (f a).num*d=mass a*(f a).den := point a (.head _)
    have ht : t.num*d=total as mass*t.den := ih (fun b hb => point b (.tail _ hb))
    change ((f a).num*t.den+t.num*(f a).den)*d=(mass a+total as mass)*((f a).den*t.den)
    rw [rightDistribute,mulSwap (f a).num t.den d,he,mulSwap t.num (f a).den d,ht,
      Weights.mulAssoc (mass a), Weights.mulAssoc (total as mass),Weights.mulComm t.den (f a).den,
      rightDistribute]

/-- The reading of a test with a common positive denominator d on each atom. -/
def average (p : Law X W) (f : X → W) (d : W) (hd : 0<d) : Ratio W :=
  ⟨total p.support (fun x => p.mass x*f x),p.scale*d,positiveProduct p.positive hd⟩

private theorem cancel {a b c : W} (hc : 0<c) (h : a*c=b*c) : a=b := by
  have eq := (Weights.mulComm c a).trans (h.trans (Weights.mulComm b c))
  rcases Weights.trichotomy a b with lt | e | gt
  · have bad := Weights.mulStrict hc lt
    rw [eq] at bad
    exact (Weights.irrefl _ bad).elim
  · exact e
  · have bad := Weights.mulStrict hc gt
    rw [eq] at bad
    exact (Weights.irrefl _ bad).elim

/-- Bayes' rectangle equation extracted from the original joint. -/
private theorem jointRectangle (p : Law X W) (k : Kernel X S W) (s : S) (q : X → Ratio W)
    (hq : Compatible p k s q) (x : X) :
    (q x).num*(push p k).mass s=jointNumerator p k s x*(q x).den := by
  have e := hq x
  change ((q x).num*(push p k).mass s)*(p.scale*k.scale) =
    jointNumerator p k s x*((q x).den*(p.scale*k.scale)) at e
  rw [← Weights.mulAssoc (jointNumerator p k s x)] at e
  exact cancel (positiveProduct p.positive k.positive) e

private theorem nullJoint (p : Law X W) (k : Kernel X S W) (s : S)
    (hs : (push p k).mass s=0) (x : X) : jointNumerator p k s x=0 := by
  let q := fun _ : X => (⟨0,1,Weights.zeroOne⟩ : Ratio W)
  have h := jointRectangle p k s q (null_signal_not_identified p k s hs q) x
  change (0:W)*(push p k).mass s = jointNumerator p k s x*1 at h
  rw [Weights.zeroMul,Weights.mulComm _ 1,Weights.oneMul] at h
  exact h.symm

def jointTest (p : Law X W) (k : Kernel X S W) (s : S) (f : X → W) : W :=
  total p.support (fun x => jointNumerator p k s x*f x)

private theorem zeroJointTest (p : Law X W) (k : Kernel X S W) (s : S) (f : X → W)
    (hz : (push p k).mass s=0) : jointTest p k s f=0 := by
  exact (sumMap p.support (g := fun _ => 0) (fun x _ =>
    (congrArg (· * f x) (nullJoint p k s hz x)).trans (Weights.zeroMul _))).trans (sumZero _)

/-- An explicit version on all signals; a null row contributes zero even though
its chosen posterior row need not be the zero law. -/
theorem fine_test_balance [DecidableEq W] (p : Law X W) (k : Kernel X S W) (s : S) (f : X → W) :
    (push p k).mass s*total (posteriorRow p k s).support (fun x => (posteriorRow p k s).mass x*f x) =
      jointTest p k s f*(posteriorRow p k s).scale := by
  rcases Weights.zeroOrPositive ((push p k).mass s) with hz | hs
  · rw [zeroJointTest p k s f hz,hz,Weights.zeroMul,Weights.zeroMul]
  · rw [posteriorRow_supported p k s hs]
    exact Weights.mulComm _ _

theorem signal_mass (p : Law X W) (k : Kernel X S W) (l : Kernel S T W) (t : T) :
    (push (push p k) l).mass t=(push p (compose k l)).mass t :=
  marginal_compose _ _ _ _ _

/-- The two orders of summation compute the absolute payoff mass of the
same joint experiment, including all intermediary signals. -/
theorem joint_test_compose (p : Law X W) (k : Kernel X S W) (l : Kernel S T W) (t : T) (f : X → W) :
    total k.support (fun s => jointTest p k s f*l.weight s t)=jointTest p (compose k l) t f := by
  let weighted := fun x => p.mass x*f x
  have factor (c : Kernel X S W) (s : S) : jointTest p c s f=marginal p.support weighted c.weight s :=
    sumMap _ (fun x _ => mulSwap (p.mass x) (c.weight x s) (f x))
  have body := sumMap k.support (fun s _ => congrArg (· * l.weight s t) (factor k s))
  apply body.trans
  apply (marginal_compose p.support weighted k l t).trans
  exact sumMap _ (fun x _ => mulSwap (p.mass x) (f x) ((compose k l).weight x t))

private theorem cell_test [DecidableEq W] (p : Law X W) (k : Kernel X S W) (l : Kernel S T W)
    (t : T) (ht : 0<(push (push p k) l).mass t) (s : S) (f : X → W) (d : W) (hd : 0<d) :
    Ratio.Equivalent
      (Ratio.product ((posterior (push p k) l t ht).atPoint s) (average (posteriorRow p k s) f d hd))
      ⟨jointTest p k s f*l.weight s t, (push (push p k) l).mass t*d,positiveProduct ht hd⟩ := by
  let u := (push p k).mass s
  let v := l.weight s t
  let h := posteriorRow p k s
  let m := total h.support (fun x => h.mass x*f x)
  let b := (push (push p k) l).mass t
  change ((u*v)*m)*(b*d)=(jointTest p k s f*v)*(b*(h.scale*d))
  rw [mulSwap u v m,show u*m=jointTest p k s f*h.scale from fine_test_balance p k s f,
    mulSwap (jointTest p k s f) h.scale v,Weights.mulAssoc,flip h.scale b d]

/-- The posterior after the two forward channels agrees, test by test, with
the reverse mixture. No reverse law or calibration is supplied as a premise. -/
theorem posterior_tower [DecidableEq W] (p : Law X W) (k : Kernel X S W) (l : Kernel S T W)
    (t : T) (ht : 0<(push (push p k) l).mass t) (f : X → W) (d : W) (hd : 0<d) :
    Ratio.Equivalent
      (ratioTotal k.support (fun s => Ratio.product ((posterior (push p k) l t ht).atPoint s)
        (average (posteriorRow p k s) f d hd)))
      (average (posterior p (compose k l) t ((signal_mass p k l t) ▸ ht)) f d hd) := by
  apply Ratio.equivalent_trans
    (sumRead k.support _ _ _ (positiveProduct ht hd) (fun s _ => cell_test p k l t ht s f d hd))
  change total k.support (fun s => jointTest p k s f*l.weight s t)*((push p (compose k l)).mass t*d) =
    jointTest p (compose k l) t f*((push (push p k) l).mass t*d)
  rw [joint_test_compose,signal_mass]

def expectation (p : Law X W) (f : X → Ratio W) : Ratio W :=
  ratioTotal p.support (fun x => Ratio.product (p.atPoint x) (f x))

private theorem rowSupport [DecidableEq W] (p : Law X W) (k : Kernel X S W) (s : S) :
    (posteriorRow p k s).support=p.support := by
  by_cases z : (push p k).mass s=0
  · rw [posteriorRow,dite_eq_left z]
  · rw [posteriorRow,dite_eq_right z]; rfl

private theorem mean_of_rep (p : Law X W) (f : X → Ratio W) (v : X → W) (d : W) (hd : 0<d)
    (rep : ∀ x, x ∈ p.support → Ratio.Equivalent (f x) ⟨v x,d,hd⟩) :
    Ratio.Equivalent (expectation p f) (average p v d hd) := by
  apply sumRead p.support _ _ _ (positiveProduct p.positive hd)
  intro x hx
  change (p.mass x*(f x).num)*(p.scale*d)=(p.mass x*v x)*(p.scale*(f x).den)
  rw [exchange (p.mass x) (f x).num p.scale d,exchange (p.mass x) (v x) p.scale (f x).den,
    show (f x).num*d=v x*(f x).den from rep x hx]

private theorem basisPos (xs : List X) (f : X → W) (pos : ∀ x, 0<f x) : 0<productOf xs f := by
  induction xs with
  | nil => exact Weights.zeroOne
  | cons x xs ih => exact positiveProduct (pos x) ih

private theorem basisEq [DecidableEq X] (xs : List X) (f : X → W) (x : X) (mem : x ∈ xs) :
    f x*factor xs f x=productOf xs f := by
  induction xs with
  | nil => cases mem
  | cons a as ih =>
    change f x*(if x=a then productOf as f else f a*factor as f x)=f a*productOf as f
    by_cases e : x=a
    · rw [ite_eq_left e,e]
    · rw [ite_eq_right e,flip,ih (by cases mem with
      | head => exact (e rfl).elim
      | tail _ m => exact m)]

/-- Every rational-valued test, including independently presented denominators
at each hidden state. Signed tests are pairs of these nonnegative readings. -/
theorem all_test_tower [DecidableEq W] [DecidableEq X] (p : Law X W) (k : Kernel X S W)
    (l : Kernel S T W) (t : T) (ht : 0<(push (push p k) l).mass t) (f : X → Ratio W) :
    Ratio.Equivalent
      (ratioTotal k.support (fun s => Ratio.product ((posterior (push p k) l t ht).atPoint s)
        (expectation (posteriorRow p k s) f)))
      (expectation (posterior p (compose k l) t ((signal_mass p k l t) ▸ ht)) f) := by
  let d := productOf p.support (fun x => (f x).den)
  let v := fun x => (f x).num*factor p.support (fun y => (f y).den) x
  have hd : 0<d := basisPos _ _ (fun x => (f x).denPositive)
  have rep (x : X) (hx : x ∈ p.support) : Ratio.Equivalent (f x) ⟨v x,d,hd⟩ := by
    change (f x).num*productOf p.support (fun y => (f y).den)=((f x).num*_)*(f x).den
    rw [← basisEq _ _ x hx,mulSwap (f x).num,Weights.mulAssoc]
  let coarse := posterior p (compose k l) t ((signal_mass p k l t) ▸ ht)
  apply Ratio.equivalent_trans _ (Ratio.equivalent_symm (mean_of_rep coarse f v d hd rep))
  have term (s : S) := Ratio.equivalent_trans (Ratio.product_congr
    (Ratio.equivalent_refl ((posterior (push p k) l t ht).atPoint s))
    (mean_of_rep (posteriorRow p k s) f v d hd (fun x hx => rep x (rowSupport p k s ▸ hx))))
    (cell_test p k l t ht s v d hd)
  apply Ratio.equivalent_trans (sumRead k.support _ _ _ (positiveProduct ht hd) (fun s _ => term s))
  change total k.support (fun s => jointTest p k s v*l.weight s t)*((push p (compose k l)).mass t*d) =
    jointTest p (compose k l) t v*((push (push p k) l).mass t*d)
  rw [joint_test_compose,signal_mass]

/-- A genuine finite coarsening kernel. Its rows put unit mass on the
specified image, so no conditional independence assumption has to be added
when the final signal is a function of the intermediate one. -/
private theorem singleSum [DecidableEq T] (ts : List T) (hn : ts.Nodup) (t : T) (h : t ∈ ts) :
    total ts (fun j => if t=j then (1:W) else 0)=1 := by
  induction ts with
  | nil => cases h
  | cons j js ih =>
    cases hn with
    | cons fresh dist =>
      by_cases eq : t=j
      · change (if t=j then (1:W) else 0)+total js _=1
        rw [ite_eq_left eq]
        have z := sumMap js (f := fun y => if t=y then (1:W) else 0) (g := fun _ => 0)
          (fun y mem => ite_eq_right (fun e => fresh y mem (eq.symm.trans e)))
        rw [z,sumZero,Weights.addComm,Weights.zeroAdd]
      · change (if t=j then (1:W) else 0)+total js _=1
        rw [ite_eq_right eq,Weights.zeroAdd]
        apply ih dist
        cases h with
        | head => exact (eq rfl).elim
        | tail _ m => exact m

def coarsening [DecidableEq T] (ts : List T) (hn : ts.Nodup) (g : S → T)
    (covers : ∀ s, g s ∈ ts) : Kernel S T W where
  support := ts
  distinct := hn
  weight := fun s t => if g s=t then 1 else 0
  offSupport := fun s t => by
    by_cases h : g s=t
    · exact Or.inl (h ▸ covers s)
    · exact Or.inr (ite_eq_right h)
  scale := 1
  positive := Weights.zeroOne
  normalized := fun s => singleSum _ hn (g s) (covers s)

theorem coarsened_tower [DecidableEq W] [DecidableEq X] [DecidableEq T] (p : Law X W)
    (k : Kernel X S W) (ts : List T) (hn : ts.Nodup) (g : S → T) (covers : ∀ s, g s ∈ ts)
    (t : T) (ht : 0<(push (push p k) (coarsening ts hn g covers)).mass t) (f : X → Ratio W) :
    let l : Kernel S T W := coarsening ts hn g covers
    Ratio.Equivalent
      (ratioTotal k.support (fun s => Ratio.product ((posterior (push p k) l t ht).atPoint s)
        (expectation (posteriorRow p k s) f)))
      (expectation (posterior p (compose k l) t ((signal_mass p k l t) ▸ ht)) f) :=
  all_test_tower p k _ t ht f

private def uniformBool : Law Bool Nat :=
  let k := ofBinaryChannel (⟨1,1,1,1,by decide,by decide,by decide,by decide,rfl⟩ : BinaryChannel Nat)
  ⟨k.support,k.distinct,k.weight false,k.offSupport false,k.scale,k.positive,k.normalized false⟩

/-- The common visible marginal cannot replace the joint. These two actual
channels give the same signal law under a common hidden prior, yet invert
that same report to three quarters and one quarter for one hidden state. -/
theorem marginal_rival :
    let p := uniformBool
    let k := ofBinaryChannel (⟨3,1,1,3,by decide,by decide,by decide,by decide,rfl⟩ : BinaryChannel Nat)
    let k' := ofBinaryChannel (⟨1,3,3,1,by decide,by decide,by decide,by decide,rfl⟩ : BinaryChannel Nat)
    (∀ s, Ratio.Equivalent ((push p k).atPoint s) ((push p k').atPoint s)) ∧
    Ratio.Equivalent ((posteriorRow p k true).atPoint false) ⟨3,4,by decide⟩ ∧
    Ratio.Equivalent ((posteriorRow p k' true).atPoint false) ⟨1,4,by decide⟩ ∧
    ¬Ratio.Equivalent ((posteriorRow p k true).atPoint false) ((posteriorRow p k' true).atPoint false) := by
  refine ⟨fun s => ?_,rfl,rfl,?_⟩
  · cases s <;> rfl
  · intro h
    change 3*4=1*4 at h
    exact (by decide : ¬(3*4=1*4)) h

end PosteriorComposition

#print axioms PosteriorComposition.joint_test_compose
#print axioms PosteriorComposition.fine_test_balance
#print axioms PosteriorComposition.signal_mass
#print axioms PosteriorComposition.posterior_tower
#print axioms PosteriorComposition.all_test_tower
#print axioms PosteriorComposition.coarsened_tower
#print axioms PosteriorComposition.marginal_rival
