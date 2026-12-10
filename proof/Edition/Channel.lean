import Edition.NatArithmetic

/-! Ratio representatives for the binary-report and empirical-odds theorems.
The ordering and operations below are independent of any report or update. -/
set_option genInjectivity false

namespace Edition.Channel

universe u v w uM uE

class Weights (W : Type u) extends Add W, Mul W, Zero W, One W, LT W where
  addAssoc : ∀ x y z : W, (x+y)+z = x+(y+z)
  addComm : ∀ x y : W, x+y = y+x
  zeroAdd : ∀ x : W, 0+x = x
  mulAssoc : ∀ x y z : W, (x*y)*z = x*(y*z)
  mulComm : ∀ x y : W, x*y = y*x
  oneMul : ∀ x : W, 1*x = x
  zeroMul : ∀ x : W, 0*x = 0
  distribute : ∀ x y z : W, x*(y+z) = x*y+x*z
  zeroOne : (0 : W) < 1
  zeroOrPositive : ∀ x : W, x = 0 ∨ 0 < x
  trichotomy : ∀ x y : W, x < y ∨ x = y ∨ y < x
  irrefl : ∀ x : W, ¬ x < x
  trans : ∀ {x y z : W}, x < y → y < z → x < z
  addStrict : ∀ c {x y : W}, x < y → c+x < c+y
  mulStrict : ∀ {c x y : W}, 0 < c → x < y → c*x < c*y

instance natWeights : Weights Nat where
  add := Nat.add
  mul := Nat.mul
  zero := 0
  one := 1
  lt := Nat.lt
  addAssoc := Nat.add_assoc
  addComm := Nat.add_comm
  zeroAdd := Nat.zero_add
  mulAssoc := Edition.Arithmetic.mul_assoc
  mulComm := Nat.mul_comm
  oneMul := Nat.one_mul
  zeroMul := Nat.zero_mul
  distribute := Nat.mul_add
  zeroOne := Nat.zero_lt_one
  zeroOrPositive := Nat.eq_zero_or_pos
  trichotomy := Nat.lt_trichotomy
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  addStrict := fun c {_ _} h => Nat.add_lt_add_left h c
  mulStrict := fun {_ _ _} hc h => Nat.mul_lt_mul_of_pos_left h hc

variable {W : Type u} [Weights W]

private theorem mulZero (x : W) : x * 0 = 0 :=
  (Weights.mulComm _ _).trans (Weights.zeroMul x)

theorem positiveProduct {x y : W} (hx : 0 < x) (hy : 0 < y) : 0 < x*y := by
  have h := Weights.mulStrict hx hy
  rw [mulZero] at h
  exact h

private theorem positiveSumLeft {x : W} (hx : 0 < x) (y : W) : 0 < x+y := by
  rcases Weights.zeroOrPositive y with rfl | hy
  · rw [Weights.addComm, Weights.zeroAdd]
    exact hx
  · have h := Weights.addStrict x hy
    rw [Weights.addComm x 0, Weights.zeroAdd] at h
    exact Weights.trans hx h

private theorem reflectStrict (f : W → W) (strict : ∀ {x y}, x < y → f x < f y)
    (x y : W) : f x < f y ↔ x < y := by
  refine ⟨fun h => ?_, strict⟩
  rcases Weights.trichotomy x y with xy | rfl | yx
  · exact xy
  · exact (Weights.irrefl _ h).elim
  · exact (Weights.irrefl _ (Weights.trans h (strict yx))).elim

private theorem reflectEqual (f : W → W) (strict : ∀ {x y}, x < y → f x < f y)
    (x y : W) : f x = f y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg f⟩
  rcases Weights.trichotomy x y with xy | xy | yx
  · have bad := strict xy
    rw [h] at bad
    exact (Weights.irrefl _ bad).elim
  · exact xy
  · have bad := strict yx
    rw [h] at bad
    exact (Weights.irrefl _ bad).elim

structure Ratio (W : Type u) [Weights W] where
  num : W
  den : W
  denPositive : 0 < den

namespace Ratio

def Below (r s : Ratio W) : Prop := r.num*s.den < s.num*r.den

def Equivalent (r s : Ratio W) : Prop := r.num*s.den = s.num*r.den

/-- The common factor is retained on both sides. -/
def scale (r : Ratio W) (c : W) (hc : 0 < c) : Ratio W :=
  ⟨r.num*c, r.den*c, positiveProduct r.denPositive hc⟩

private theorem middle (x c y : W) : (x*c)*y = x*(y*c) :=
  (Weights.mulAssoc x c y).trans (congrArg (fun t => x*t) (Weights.mulComm c y))

theorem equivalent_scale (r : Ratio W) (c : W) (hc : 0 < c) :
    Equivalent (scale r c hc) r := middle r.num c r.den

end Ratio

def prior (p n : W) (hp : 0 < p) : Ratio W :=
  ⟨p, p+n, positiveSumLeft hp n⟩

def posterior (p n a b : W) (hz : 0 < p*a+n*b) : Ratio W :=
  ⟨p*a, p*a+n*b, hz⟩

private theorem priorCross (p n a b : W) : p*(p*a+n*b) = p*(p*a)+(p*n)*b := by
  rw [Weights.distribute, Weights.mulAssoc p n b]

private theorem postCross (p n a : W) : (p*a)*(p+n) = p*(p*a)+(p*n)*a := by
  rw [Weights.distribute, Weights.mulComm (p*a) p, Ratio.middle p a n, Weights.mulAssoc p n a]

/-- All three directions hold with positive prior masses on both alternatives
and positive evidence. Neither conditional weight must be individually positive. -/
theorem report_change (p n a b : W) (hp : 0 < p) (hn : 0 < n)
    (hz : 0 < p*a+n*b) :
    (Ratio.Below (prior p n hp) (posterior p n a b hz) ↔ b < a) ∧
    (Ratio.Equivalent (posterior p n a b hz) (prior p n hp) ↔ a = b) ∧
    (Ratio.Below (posterior p n a b hz) (prior p n hp) ↔ a < b) := by
  let f := fun s : W => p*(p*a)+(p*n)*s
  have strict : ∀ {x y : W}, x < y → f x < f y :=
    fun xy => Weights.addStrict _ (Weights.mulStrict (positiveProduct hp hn) xy)
  change (p*(p*a+n*b) < (p*a)*(p+n) ↔ _) ∧
    ((p*a)*(p+n) = p*(p*a+n*b) ↔ _) ∧ ((p*a)*(p+n) < p*(p*a+n*b) ↔ _)
  rw [priorCross, postCross]
  exact ⟨reflectStrict f strict b a, reflectEqual f strict a b, reflectStrict f strict a b⟩

/-- Independent rational denominators are cleared by multiplication. -/
def rationalPosterior (p n : W) (a b : Ratio W)
    (hz : 0 < p*(a.num*b.den)+n*(b.num*a.den)) : Ratio W :=
  posterior p n (a.num*b.den) (b.num*a.den) hz

theorem rational_report_change (p n : W) (hp : 0 < p) (hn : 0 < n) (a b : Ratio W)
    (hz : 0 < p*(a.num*b.den)+n*(b.num*a.den)) :
    (Ratio.Below (prior p n hp) (rationalPosterior p n a b hz) ↔ Ratio.Below b a) ∧
    (Ratio.Equivalent (rationalPosterior p n a b hz) (prior p n hp) ↔ Ratio.Equivalent a b) ∧
    (Ratio.Below (rationalPosterior p n a b hz) (prior p n hp) ↔ Ratio.Below a b) :=
  report_change p n _ _ hp hn hz

/-- Two strictly interior binary rows. Their common row total is the omitted
common denominator. In both rows the observed token is the first outcome. -/
structure BinaryChannel (W : Type u) [Weights W] where
  hit : W
  miss : W
  falseHit : W
  trueMiss : W
  hitPositive : 0 < hit
  missPositive : 0 < miss
  falseHitPositive : 0 < falseHit
  trueMissPositive : 0 < trueMiss
  sameTotal : hit+miss = falseHit+trueMiss

def BinaryChannel.update (c : BinaryChannel W) (p n : W) (hp : 0 < p) : Ratio W :=
  posterior p n c.hit c.falseHit
    (positiveSumLeft (positiveProduct hp c.hitPositive) _)

theorem three_channels (p n : W) (hp : 0 < p) (hn : 0 < n) :
    (∃ c : BinaryChannel W, Ratio.Below (prior p n hp) (c.update p n hp)) ∧
    (∃ c : BinaryChannel W, Ratio.Equivalent (c.update p n hp) (prior p n hp)) ∧
    (∃ c : BinaryChannel W, Ratio.Below (c.update p n hp) (prior p n hp)) := by
  let low : W := 1
  let high : W := 1+1
  have lo : (0:W) < low := Weights.zeroOne
  have lt : low < high := by
    have h := Weights.addStrict (1:W) lo
    rw [Weights.addComm (1:W) 0, Weights.zeroAdd] at h
    exact h
  have hi := Weights.trans lo lt
  let promote : BinaryChannel W := ⟨high,low,low,high,hi,lo,lo,hi,Weights.addComm _ _⟩
  let neutral : BinaryChannel W := ⟨low,high,low,high,lo,hi,lo,hi,rfl⟩
  let oppose : BinaryChannel W := ⟨low,high,high,low,lo,hi,hi,lo,Weights.addComm _ _⟩
  exact ⟨⟨promote, (report_change p n _ _ hp hn _).1.mpr lt⟩,
    ⟨neutral, (report_change p n _ _ hp hn _).2.1.mpr rfl⟩,
    ⟨oppose, (report_change p n _ _ hp hn _).2.2.mpr lt⟩⟩

theorem nat_rational_report_change (p n : Nat) (hp : 0 < p) (hn : 0 < n) (a b : Ratio Nat)
    (hz : 0 < p*(a.num*b.den)+n*(b.num*a.den)) :
    (Ratio.Below (prior p n hp) (rationalPosterior p n a b hz) ↔ Ratio.Below b a) ∧
    (Ratio.Equivalent (rationalPosterior p n a b hz) (prior p n hp) ↔ Ratio.Equivalent a b) ∧
    (Ratio.Below (rationalPosterior p n a b hz) (prior p n hp) ↔ Ratio.Below a b) :=
  rational_report_change p n hp hn a b hz

theorem nat_three_channels (p n : Nat) (hp : 0 < p) (hn : 0 < n) :
    (∃ c : BinaryChannel Nat, Ratio.Below (prior p n hp) (c.update p n hp)) ∧
    (∃ c : BinaryChannel Nat, Ratio.Equivalent (c.update p n hp) (prior p n hp)) ∧
    (∃ c : BinaryChannel Nat, Ratio.Below (c.update p n hp) (prior p n hp)) :=
  three_channels p n hp hn

/-- Division of ratio representatives is available exactly when the divisor
has positive numerator. -/
def Ratio.odds (r s : Ratio W) (hs : 0 < s.num) : Ratio W :=
  ⟨r.num*s.den, s.num*r.den, positiveProduct hs r.denPositive⟩

def normalizedWeight (priorMass likelihood normalizer : W) (hz : 0 < normalizer) : Ratio W :=
  ⟨priorMass*likelihood,normalizer,hz⟩

theorem shared_evidence_odds (p q w₁ w₂ z : W) (same : w₁ = w₂) (hq : 0 < q)
    (hw : 0 < w₂) (hz : 0 < z) :
    Ratio.Equivalent (Ratio.odds (normalizedWeight p w₁ z hz) (normalizedWeight q w₂ z hz)
      (positiveProduct hq hw)) ⟨p,q,hq⟩ := by
  cases same
  change ((p*w₁)*z)*q = p*((q*w₁)*z)
  rw [Weights.mulAssoc p w₁ z, Weights.mulAssoc q w₁ z]
  exact Ratio.middle _ _ _

/-- Equality of laws for each policy suffices for every weight read from a
fixed event on that law. Histories, policies and events need no finiteness. -/
theorem empirical_odds {M : Type uM} {A : Type v} {L : Type w} {E : Type uE}
    (law : M → A → L) (read : L → E → W) (priorMass : M → W) {m n : M}
    (same : ∀ a, law m a = law n a) (a : A) (e : E) (z : W)
    (hn : 0 < priorMass n) (he : 0 < read (law n a) e) (hz : 0 < z) :
    Ratio.Equivalent
      (Ratio.odds (normalizedWeight (priorMass m) (read (law m a) e) z hz)
        (normalizedWeight (priorMass n) (read (law n a) e) z hz) (positiveProduct hn he))
      ⟨priorMass m, priorMass n, hn⟩ :=
  shared_evidence_odds _ _ _ _ _ (congrArg (fun l => read l e) (same a)) hn he hz

/-- The policy at a step may use the entire chronological prefix. -/
def historyWeight {A : Type v} {S : Type w} (policy : List (A × S) → A → W)
    (kernel : List (A × S) → A → S → W) (past : List (A × S)) : List (A × S) → W
  | [] => 1
  | (a,s)::tail => (policy past a * kernel past a s) *
      historyWeight policy kernel (past ++ [(a,s)]) tail

theorem historyWeight_eq {A : Type v} {S : Type w} (policy : List (A × S) → A → W)
    (k₁ k₂ : List (A × S) → A → S → W)
    (same : ∀ h a s, policy h a ≠ 0 → k₁ h a s = k₂ h a s) (past trace : List (A × S)) :
    historyWeight policy k₁ past trace = historyWeight policy k₂ past trace := by
  induction trace generalizing past with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨a,s⟩ := step
    change (policy past a * k₁ past a s) * _ = (policy past a * k₂ past a s) * _
    rcases Weights.zeroOrPositive (policy past a) with h | h
    · rw [h, Weights.zeroMul, Weights.zeroMul, Weights.zeroMul, Weights.zeroMul]
    · have active : policy past a ≠ 0 := by
        intro e
        rw [e] at h
        exact Weights.irrefl _ h
      rw [same past a s active, ih (past ++ [(a,s)])]

theorem adaptive_odds_unchanged {A : Type v} {S : Type w} (policy : List (A × S) → A → W)
    (k₁ k₂ : List (A × S) → A → S → W)
    (same : ∀ h a s, policy h a ≠ 0 → k₁ h a s = k₂ h a s)
    (trace : List (A × S)) (p q z : W) (hq : 0 < q) (hz : 0 < z)
    (he : 0 < historyWeight policy k₂ [] trace) :
    Ratio.Equivalent
      (Ratio.odds (normalizedWeight p (historyWeight policy k₁ [] trace) z hz)
        (normalizedWeight q (historyWeight policy k₂ [] trace) z hz) (positiveProduct hq he))
      ⟨p,q,hq⟩ :=
  shared_evidence_odds _ _ _ _ _ (historyWeight_eq _ _ _ same [] trace) hq he hz

namespace Ratio

private theorem interchange (a b c d : W) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [Weights.mulAssoc a b (c*d), ← Weights.mulAssoc b c d, Weights.mulComm b c,
    Weights.mulAssoc c b d, ← Weights.mulAssoc a c (b*d)]

theorem equivalent_refl (r : Ratio W) : Equivalent r r := rfl

theorem equivalent_symm {r s : Ratio W} (h : Equivalent r s) : Equivalent s r := h.symm

private theorem align {r s : Ratio W} (h : Equivalent r s) (c d : W) :
    (r.num*c)*(s.den*d) = (s.num*d)*(r.den*c) := by
  rw [interchange r.num c s.den d, show r.num*s.den = s.num*r.den from h,
    Weights.mulComm c d, interchange s.num r.den d c]

private theorem reverseAlign {r s : Ratio W} (h : Equivalent r s) (c d : W) :
    (r.num*c)*(d*s.den) = (s.num*d)*(c*r.den) := by
  rw [Weights.mulComm d s.den, Weights.mulComm c r.den]
  exact align h c d

private theorem mulRightStrict {c : W} (hc : 0 < c) {x y : W} (h : x < y) : x*c < y*c := by
  rw [Weights.mulComm x c, Weights.mulComm y c]
  exact Weights.mulStrict hc h

theorem below_congr {r r' s s' : Ratio W} (hr : Equivalent r r') (hs : Equivalent s s') :
    Below r s ↔ Below r' s' := by
  have a := reflectStrict (fun x => x*(r'.den*s'.den))
    (mulRightStrict (positiveProduct r'.denPositive s'.denPositive)) (r.num*s.den) (s.num*r.den)
  have b := reflectStrict (fun x => x*(r.den*s.den))
    (mulRightStrict (positiveProduct r.denPositive s.denPositive)) (r'.num*s'.den) (s'.num*r'.den)
  change _ < _ ↔ _ < _
  refine a.symm.trans ?_
  change (r.num*s.den)*(r'.den*s'.den) < (s.num*r.den)*(r'.den*s'.den) ↔ _
  rw [align hr s.den s'.den, reverseAlign hs r.den r'.den]
  exact b

theorem equivalent_congr {r r' s s' : Ratio W} (hr : Equivalent r r') (hs : Equivalent s s') :
    Equivalent r s ↔ Equivalent r' s' := by
  have a := reflectEqual (fun x => x*(r'.den*s'.den))
    (mulRightStrict (positiveProduct r'.denPositive s'.denPositive)) (r.num*s.den) (s.num*r.den)
  have b := reflectEqual (fun x => x*(r.den*s.den))
    (mulRightStrict (positiveProduct r.denPositive s.denPositive)) (r'.num*s'.den) (s'.num*r'.den)
  refine a.symm.trans ?_
  change (r.num*s.den)*(r'.den*s'.den) = (s.num*r.den)*(r'.den*s'.den) ↔ _
  rw [align hr s.den s'.den, reverseAlign hs r.den r'.den]
  exact b

theorem equivalent_trans {r s t : Ratio W} (h : Equivalent r s) (h' : Equivalent s t) :
    Equivalent r t := (equivalent_congr (equivalent_refl r) h').mp h

def product (r s : Ratio W) : Ratio W :=
  ⟨r.num*s.num, r.den*s.den, positiveProduct r.denPositive s.denPositive⟩

theorem product_congr {r r' s s' : Ratio W} (hr : Equivalent r r') (hs : Equivalent s s') :
    Equivalent (product r s) (product r' s') := by
  change (r.num*s.num)*(r'.den*s'.den) = (r'.num*s'.num)*(r.den*s.den)
  rw [interchange r.num s.num r'.den s'.den, show r.num*r'.den = r'.num*r.den from hr,
    show s.num*s'.den = s'.num*s.den from hs, interchange r'.num r.den s'.num s.den]

theorem odds_congr {r r' s s' : Ratio W} (hr : Equivalent r r') (hs : Equivalent s s')
    (hp : 0 < s.num) (hp' : 0 < s'.num) :
    Equivalent (odds r s hp) (odds r' s' hp') := by
  change (r.num*s.den)*(s'.num*r'.den) = (r'.num*s'.den)*(s.num*r.den)
  rw [Weights.mulComm s'.num r'.den, interchange r.num s.den r'.den s'.num,
    show r.num*r'.den = r'.num*r.den from hr, Weights.mulComm s.den s'.num,
    show s'.num*s.den = s.num*s'.den from hs.symm,
    Weights.mulComm s.num s'.den, interchange r'.num r.den s'.den s.num, Weights.mulComm r.den s.num]

theorem common_product_odds (p q l : Ratio W) (hq : 0 < q.num) (hl : 0 < l.num) :
    Equivalent (odds (product p l) (product q l) (positiveProduct hq hl)) (odds p q hq) := by
  change ((p.num*l.num)*(q.den*l.den))*(q.num*p.den) =
    (p.num*q.den)*((q.num*l.num)*(p.den*l.den))
  rw [interchange p.num l.num q.den l.den, interchange q.num l.num p.den l.den]
  exact middle _ _ _

/-- Multiplication by a reciprocal keeps all normalizing factors explicit. -/
def inverse (s : Ratio W) (hp : 0 < s.num) : Ratio W := ⟨s.den,s.num,hp⟩

def updated (p likelihood z : Ratio W) (hz : 0 < z.num) : Ratio W :=
  product (product p likelihood) (inverse z hz)

theorem shared_rational_odds (p q l₁ l₂ z : Ratio W) (same : Equivalent l₁ l₂)
    (hq : 0 < q.num) (hl : 0 < l₂.num) (hz : 0 < z.num) :
    Equivalent (odds (updated p l₁ z hz) (updated q l₂ z hz)
      (positiveProduct (positiveProduct hq hl) z.denPositive)) (odds p q hq) := by
  have swap := product_congr (product_congr (equivalent_refl p) same) (equivalent_refl (inverse z hz))
  apply equivalent_trans (odds_congr swap (equivalent_refl (updated q l₂ z hz)) _ _)
  exact equivalent_trans
    (common_product_odds (product p l₂) (product q l₂) (inverse z hz)
      (positiveProduct hq hl) z.denPositive)
    (common_product_odds p q l₂ hq hl)

end Ratio

/-- Summing either outcome row gives the same unit when divided by its
common total. This is what permits using unnormalized row counts. -/
def BinaryChannel.unitProbability (c : BinaryChannel W) :
    Ratio W := ⟨c.hit+c.miss,c.hit+c.miss,positiveSumLeft c.hitPositive _⟩

def BinaryChannel.hitLikelihood (c : BinaryChannel W) : Ratio W :=
  ⟨c.hit,c.hit+c.miss,positiveSumLeft c.hitPositive _⟩

def BinaryChannel.falseLikelihood (c : BinaryChannel W) : Ratio W :=
  ⟨c.falseHit,c.hit+c.miss,positiveSumLeft c.hitPositive _⟩

theorem BinaryChannel.normalized (c : BinaryChannel W) :
    Ratio.Equivalent c.unitProbability ⟨1,1,Weights.zeroOne⟩ ∧
    Ratio.Equivalent ⟨c.falseHit+c.trueMiss,c.hit+c.miss,positiveSumLeft c.hitPositive _⟩
      (⟨1,1,Weights.zeroOne⟩ : Ratio W) := by
  change (c.hit+c.miss)*1 = 1*(c.hit+c.miss) ∧ (c.falseHit+c.trueMiss)*1 = 1*(c.hit+c.miss)
  rw [← c.sameTotal]
  exact ⟨Weights.mulComm _ 1, Weights.mulComm _ 1⟩

private theorem distributeRight (a b c : W) : (a+b)*c = a*c+b*c := by
  rw [Weights.mulComm (a+b) c, Weights.distribute, Weights.mulComm c a, Weights.mulComm c b]

theorem BinaryChannel.update_eq_rational (c : BinaryChannel W) (p n : W) (hp : 0 < p) :
    ∃ hz, Ratio.Equivalent (rationalPosterior p n c.hitLikelihood c.falseLikelihood hz)
      (c.update p n hp) := by
  let d := c.hit+c.miss
  have hd : 0 < d := positiveSumLeft c.hitPositive _
  have hu : 0 < p*c.hit+n*c.falseHit := positiveSumLeft (positiveProduct hp c.hitPositive) _
  have denom : p*(c.hit*d)+n*(c.falseHit*d) = (p*c.hit+n*c.falseHit)*d := by
    rw [distributeRight, Weights.mulAssoc p c.hit d, Weights.mulAssoc n c.falseHit d]
  have hz : 0 < p*(c.hit*d)+n*(c.falseHit*d) := denom.symm ▸ positiveProduct hu hd
  refine ⟨hz,?_⟩
  change (p*(c.hit*d))*(p*c.hit+n*c.falseHit) = (p*c.hit)*(p*(c.hit*d)+n*(c.falseHit*d))
  rw [denom, ← Weights.mulAssoc p c.hit d]
  exact Ratio.middle _ _ _

/-- Rational history weights retain the denominator of every policy and
kernel entry, including when that denominator varies with the prefix. -/
def rationalHistoryWeight {A : Type v} {S : Type w} (policy : List (A × S) → A → Ratio W)
    (kernel : List (A × S) → A → S → Ratio W) (past : List (A × S)) : List (A × S) → Ratio W
  | [] => ⟨1,1,Weights.zeroOne⟩
  | (a,s)::tail => Ratio.product (Ratio.product (policy past a) (kernel past a s))
      (rationalHistoryWeight policy kernel (past ++ [(a,s)]) tail)

theorem rational_history_agreement {A : Type v} {S : Type w} (policy : List (A × S) → A → Ratio W)
    (k₁ k₂ : List (A × S) → A → S → Ratio W)
    (same : ∀ h a s, (policy h a).num ≠ 0 → Ratio.Equivalent (k₁ h a s) (k₂ h a s))
    (past trace : List (A × S)) :
    Ratio.Equivalent (rationalHistoryWeight policy k₁ past trace)
      (rationalHistoryWeight policy k₂ past trace) := by
  induction trace generalizing past with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨a,s⟩ := step
    refine Ratio.product_congr ?_ (ih (past ++ [(a,s)]))
    rcases Weights.zeroOrPositive (policy past a).num with h | h
    · change ((policy past a).num*(k₁ past a s).num)*_ = ((policy past a).num*(k₂ past a s).num)*_
      rw [h, Weights.zeroMul, Weights.zeroMul, Weights.zeroMul, Weights.zeroMul]
    · have active : (policy past a).num ≠ 0 := by
        intro e
        rw [e] at h
        exact Weights.irrefl _ h
      exact Ratio.product_congr (Ratio.equivalent_refl _) (same past a s active)

theorem rational_adaptive_odds {A : Type v} {S : Type w} (policy : List (A × S) → A → Ratio W)
    (k₁ k₂ : List (A × S) → A → S → Ratio W)
    (same : ∀ h a s, (policy h a).num ≠ 0 → Ratio.Equivalent (k₁ h a s) (k₂ h a s))
    (trace : List (A × S)) (p q z : Ratio W) (hq : 0 < q.num) (hz : 0 < z.num)
    (he : 0 < (rationalHistoryWeight policy k₂ [] trace).num) :
    Ratio.Equivalent
      (Ratio.odds (Ratio.updated p (rationalHistoryWeight policy k₁ [] trace) z hz)
        (Ratio.updated q (rationalHistoryWeight policy k₂ [] trace) z hz)
        (positiveProduct (positiveProduct hq he) z.denPositive)) (Ratio.odds p q hq) :=
  Ratio.shared_rational_odds _ _ _ _ _ (rational_history_agreement _ _ _ same [] trace) hq he hz

theorem rational_empirical_odds {M : Type uM} {A : Type v} {L : Type w} {E : Type uE}
    (law : M → A → L) (read : L → E → Ratio W) (priorMass : M → Ratio W) {m n : M}
    (same : ∀ a, law m a = law n a) (a : A) (e : E) (z : Ratio W)
    (hn : 0 < (priorMass n).num) (he : 0 < (read (law n a) e).num) (hz : 0 < z.num) :
    Ratio.Equivalent
      (Ratio.odds (Ratio.updated (priorMass m) (read (law m a) e) z hz)
        (Ratio.updated (priorMass n) (read (law n a) e) z hz)
        (positiveProduct (positiveProduct hn he) z.denPositive))
      (Ratio.odds (priorMass m) (priorMass n) hn) := by
  have shared : Ratio.Equivalent (read (law m a) e) (read (law n a) e) := by
    rw [same a]
    exact Ratio.equivalent_refl _
  exact Ratio.shared_rational_odds _ _ _ _ _ shared hn he hz

#print axioms natWeights
#print axioms Ratio.equivalent_scale
#print axioms Ratio.equivalent_trans
#print axioms Ratio.below_congr
#print axioms Ratio.product_congr
#print axioms Ratio.odds_congr
#print axioms report_change
#print axioms rational_report_change
#print axioms three_channels
#print axioms nat_rational_report_change
#print axioms nat_three_channels
#print axioms BinaryChannel.normalized
#print axioms BinaryChannel.update_eq_rational
#print axioms shared_evidence_odds
#print axioms empirical_odds
#print axioms historyWeight_eq
#print axioms adaptive_odds_unchanged
#print axioms Ratio.shared_rational_odds
#print axioms rational_history_agreement
#print axioms rational_adaptive_odds
#print axioms rational_empirical_odds

end Edition.Channel
