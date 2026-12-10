import Edition.RealKLExtension
set_option genInjectivity false

namespace Edition.FilterReal
open RealKLExtension
universe u

/-- An unreduced rational observation. The numerator may vanish and has no upper bound. -/
structure Fraction where
  num : Nat
  den : Nat
  pos : 0 < den

namespace Fraction
def lt (a b : Fraction) := a.num*b.den < b.num*a.den
def le (a b : Fraction) := a.num*b.den ≤ b.num*a.den

private theorem flip (a b c : Nat) : a*b*c = a*c*b := by
  rw [Arithmetic.mul_assoc,Nat.mul_comm b c,←Arithmetic.mul_assoc]

private theorem leftComm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← Arithmetic.mul_assoc,Nat.mul_comm a b,Arithmetic.mul_assoc]

private theorem exchangeMiddle (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [Arithmetic.mul_assoc,Arithmetic.mul_assoc,leftComm b c d]

private theorem exchangeOuter (a b c d : Nat) : (a*b)*(c*d)=(a*d)*(c*b) := by
  conv => lhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,leftComm]
  all_goals conv => rhs; simp only [Arithmetic.mul_assoc,Nat.mul_comm,leftComm]

private theorem dist (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem lt_le {a b c : Fraction} (h : a.lt b) (k : b.le c) : a.lt c := by
  apply Nat.lt_of_not_ge
  intro bad
  have impossible := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h c.pos)
    ((flip b.num c.den a.den) ▸ Nat.mul_le_mul_right a.den k)
  exact Nat.not_lt_of_ge ((flip c.num a.den b.den) ▸ (flip a.num c.den b.den) ▸
    Nat.mul_le_mul_right b.den bad) impossible

theorem le_lt {a b c : Fraction} (h : a.le b) (k : b.lt c) : a.lt c := by
  apply Nat.lt_of_not_ge
  intro bad
  have impossible := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right c.den h)
    ((flip b.num c.den a.den) ▸ Nat.mul_lt_mul_of_pos_right k a.pos)
  exact Nat.not_lt_of_ge ((flip c.num a.den b.den) ▸ (flip a.num c.den b.den) ▸
    Nat.mul_le_mul_right b.den bad) impossible

theorem between {p q : Fraction} (gap : p.lt q) :
    ∃ r, p.lt r ∧ r.lt q := by
  refine ⟨⟨p.num+q.num,p.den+q.den,Nat.add_pos_left p.pos _⟩,?_,?_⟩
  · change p.num*(p.den+q.den) < (p.num+q.num)*p.den
    rw [Nat.mul_add,dist]
    exact Nat.add_lt_add_left gap _
  · change (p.num+q.num)*q.den < q.num*(p.den+q.den)
    rw [Nat.mul_add,dist]
    exact Nat.add_lt_add_right gap _

def next (p : Fraction) : Fraction := ⟨p.num+p.den,p.den,p.pos⟩

theorem lt_next (p : Fraction) : p.lt p.next := by
  change p.num*p.den < (p.num+p.den)*p.den
  rw [dist]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos p.pos p.pos)

/-- A strict rational gap exceeds or equals a single tick at the
product of the two denominators. -/
theorem margin {p q a b : Fraction} (gap : p.lt q) (above : q.le a)
    (near : CloseFraction (p.den*q.den) a.num a.den b.num b.den) : p.le b := by
  let i := p.num
  let D := p.den
  let m := q.num
  let E := q.den
  let x := a.num
  let A := a.den
  let y := b.num
  let B := b.den
  have inter : (i*B)*(A*E) + A*B ≤ (y*D)*(A*E) + A*B := calc
    (i*B)*(A*E) + A*B = (i*E+1)*(A*B) := by
      rw [Nat.succ_mul]
      rw [exchangeOuter i B A E]
    _ ≤ (m*D)*(A*B) := Nat.mul_le_mul_right _ gap
    _ = (m*A)*(D*B) := by
      exact exchangeMiddle _ _ _ _
    _ ≤ (x*E)*(D*B) := Nat.mul_le_mul_right _ above
    _ = (x*B)*(D*E) := by
      exact exchangeOuter _ _ _ _
    _ ≤ (y*A)*(D*E) + A*B := near.1
    _ = (y*D)*(A*E) + A*B := by
      rw [exchangeMiddle y A D E]
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_not_lt fun bad => Nat.not_lt_of_ge inter (Nat.add_lt_add_right bad _))
    (Nat.mul_pos a.pos q.pos)

theorem unit_bound {x y : Fraction} (near : CloseFraction 1 x.num x.den y.num y.den) :
    y.le x.next := by
  have h := near.2
  rw [Nat.mul_one,Nat.mul_one] at h
  change y.num*x.den ≤ (x.num+x.den)*y.den
  exact (dist _ _ _).symm ▸ h

end Fraction

/-- A directed basis of nonempty sets of observed values. A sample witness,
a common refinement, and a small-oscillation neighborhood are all existential
in Prop. The interface supplies no enumerated approximating sequence. -/
structure Basis (I : Type u) where
  sample : I → Fraction → Prop
  inhabited : ∀ U, ∃ x, sample U x
  refine : ∀ U V, ∃ W, ∀ x, sample W x → sample U x ∧ sample V x
  oscillation : ∀ j : Nat, ∃ U, ∀ x y, sample U x → sample U y →
    CloseFraction j x.num x.den y.num y.den

variable {I : Type u} (F : Basis I)

def Eventually (P : Fraction → Prop) := ∃ U, ∀ x, F.sample U x → P x

def Lower (p : Fraction) := ∃ r, p.lt r ∧ Eventually F (r.le ·)
def Upper (q : Fraction) := ∃ r, r.lt q ∧ Eventually F (·.le r)

private theorem both {P Q : Fraction → Prop} (p : Eventually F P) (q : Eventually F Q) :
    ∃ x, P x ∧ Q x := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := q
  obtain ⟨w,toBoth⟩ := F.refine u v
  obtain ⟨x,hx⟩ := F.inhabited w
  exact ⟨x,hu x (toBoth x hx).1,hv x (toBoth x hx).2⟩

theorem upper_inhabited : ∃ q, Upper F q := by
  obtain ⟨u,small⟩ := F.oscillation 1
  obtain ⟨x,hx⟩ := F.inhabited u
  exact ⟨x.next.next,x.next,Fraction.lt_next _,u,fun y hy => Fraction.unit_bound (small x y hx hy)⟩

theorem separated {p q : Fraction} (low : Lower F p) (high : Upper F q) : p.lt q := by
  obtain ⟨a,pa,lo⟩ := low
  obtain ⟨b,bq,hi⟩ := high
  obtain ⟨x,ax,xb⟩ := both F lo hi
  exact Fraction.lt_le (Fraction.lt_le pa ax) (Nat.le_of_lt (Fraction.le_lt xb bq))

theorem located {p q : Fraction} (gap : p.lt q) : Lower F p ∨ Upper F q := by
  obtain ⟨l,pl,lq⟩ := Fraction.between gap
  obtain ⟨m,lm,mq⟩ := Fraction.between lq
  obtain ⟨v,mv,vq⟩ := Fraction.between mq
  obtain ⟨U,smallU⟩ := F.oscillation (l.den*m.den)
  obtain ⟨V,smallV⟩ := F.oscillation (m.den*v.den)
  obtain ⟨W,bothUV⟩ := F.refine U V
  obtain ⟨z,hz⟩ := F.inhabited W
  obtain ⟨zu,zv⟩ := bothUV z hz
  match Nat.lt_or_ge (z.num*m.den) (m.num*z.den) with
  | .inr above => exact .inl ⟨l,pl,U,fun y hy => Fraction.margin lm above (smallU z y zu hy)⟩
  | .inl below =>
    refine .inr ⟨v,vq,V,fun y hy => Nat.le_of_not_lt fun over => ?_⟩
    exact Nat.not_lt_of_ge (Fraction.margin mv (Nat.le_of_lt over) (smallV y z hy zv)) below

/-- Signed probes complete the two cuts at zero. A negative probe records
a strictly positive magnitude; nonnegative probes include zero. -/
inductive Probe where
  | negative (magnitude : Fraction) (positive : 0<magnitude.num)
  | nonnegative (value : Fraction)

namespace Probe
def lt : Probe → Probe → Prop
  | .negative a _, .negative b _ => b.lt a
  | .negative _ _, .nonnegative _ => True
  | .nonnegative _, .negative _ _ => False
  | .nonnegative a, .nonnegative b => a.lt b

theorem asymmetric {p q : Probe} (pq : p.lt q) (qp : q.lt p) : False := by
  cases p <;> cases q
  · exact Nat.lt_asymm pq qp
  · exact qp
  · exact pq
  · exact Nat.lt_asymm pq qp

private theorem neg_between_zero (a : Fraction) (pos : 0<a.num) :
    ∃ b : Fraction, 0<b.num ∧ b.lt a := by
  refine ⟨⟨a.num,a.den+a.den,Nat.add_pos_left a.pos _⟩,pos,?_⟩
  change a.num*a.den < a.num*(a.den+a.den)
  rw [Nat.mul_add]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos pos a.pos)
end Probe

/-- Two rounded rational rays, with inhabited sides and the constructive
disjunction for each strictly separated pair. -/
structure Cut where
  lower : Probe → Prop
  upper : Probe → Prop
  hasLower : ∃ p, lower p
  hasUpper : ∃ q, upper q
  lowerRounded : ∀ p, lower p ↔ ∃ r, p.lt r ∧ lower r
  upperRounded : ∀ q, upper q ↔ ∃ r, r.lt q ∧ upper r
  separated : ∀ {p q}, lower p → upper q → p.lt q
  located : ∀ {p q}, p.lt q → lower p ∨ upper q

def lowerRay : Probe → Prop
  | .negative _ _ => True
  | .nonnegative p => Lower F p

def upperRay : Probe → Prop
  | .negative _ _ => False
  | .nonnegative q => Upper F q

theorem lower_rounded (p : Probe) : lowerRay F p ↔ ∃ r, p.lt r ∧ lowerRay F r := by
  cases p with
  | negative a pos =>
    constructor
    · intro _
      obtain ⟨b,hb,ba⟩ := Probe.neg_between_zero a pos
      exact ⟨.negative b hb,ba,True.intro⟩
    · exact fun _ => True.intro
  | nonnegative a =>
    constructor
    · intro h
      obtain ⟨b,ab,observed⟩ := h
      obtain ⟨c,ac,cb⟩ := Fraction.between ab
      exact ⟨.nonnegative c,ac,b,cb,observed⟩
    · rintro ⟨r,ar,hr⟩
      cases r with
      | negative => exact False.elim ar
      | nonnegative r =>
        obtain ⟨t,rt,observed⟩ := hr
        exact ⟨t,Fraction.lt_le ar (Nat.le_of_lt rt),observed⟩

theorem upper_rounded (q : Probe) : upperRay F q ↔ ∃ r, r.lt q ∧ upperRay F r := by
  constructor
  · intro h
    cases q with
    | negative => exact False.elim h
    | nonnegative q =>
      obtain ⟨b,bq,observed⟩ := h
      obtain ⟨c,bc,cq⟩ := Fraction.between bq
      exact ⟨.nonnegative c,cq,b,bc,observed⟩
  · rintro ⟨r,rq,hr⟩
    cases r with
    | negative => exact False.elim hr
    | nonnegative r =>
      cases q with
      | negative => exact False.elim rq
      | nonnegative q =>
        obtain ⟨t,tr,observed⟩ := hr
        exact ⟨t,Fraction.lt_le tr (Nat.le_of_lt rq),observed⟩

def limit : Cut where
  lower := lowerRay F
  upper := upperRay F
  hasLower := ⟨.negative ⟨1,1,Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ _),True.intro⟩
  hasUpper := by
    obtain ⟨q,hq⟩ := upper_inhabited F
    exact ⟨.nonnegative q,hq⟩
  lowerRounded := lower_rounded F
  upperRounded := upper_rounded F
  separated := by
    intro p q l h
    cases q with
    | negative => exact False.elim h
    | nonnegative q =>
      cases p with
      | negative => exact True.intro
      | nonnegative p => exact separated F l h
  located := by
    intro p q gap
    cases p with
    | negative => exact .inl True.intro
    | nonnegative p =>
      cases q with
      | negative => exact False.elim gap
      | nonnegative q => exact located F gap

/-- Ordinary order-ray convergence: each accepted probe eventually brackets
the actual observations on that side. -/
def Converges (D : Cut) :=
  (∀ p, D.lower p → Eventually F (fun x => p.lt (.nonnegative x))) ∧
  (∀ q, D.upper q → Eventually F (fun x => (Probe.nonnegative x).lt q))

theorem converges : Converges F (limit F) := by
  constructor
  · intro p h
    cases p with
    | negative =>
      obtain ⟨u,_⟩ := F.oscillation 1
      exact ⟨u,fun _ _ => True.intro⟩
    | nonnegative p =>
      obtain ⟨r,pr,U,all⟩ := h
      exact ⟨U,fun x hx => Fraction.lt_le pr (all x hx)⟩
  · intro q h
    cases q with
    | negative => exact False.elim h
    | nonnegative q =>
      obtain ⟨r,rq,U,all⟩ := h
      exact ⟨U,fun x hx => Fraction.le_lt (all x hx) rq⟩

private theorem lower_inclusion {D E : Cut} (d : Converges F D) (e : Converges F E)
    {p : Probe} (hp : D.lower p) : E.lower p := by
  obtain ⟨r,pr,hr⟩ := (D.lowerRounded p).mp hp
  cases E.located pr with
  | inl hit => exact hit
  | inr above =>
    obtain ⟨x,rx,xr⟩ := both F (d.1 r hr) (e.2 r above)
    exact False.elim (Probe.asymmetric rx xr)

private theorem upper_inclusion {D E : Cut} (d : Converges F D) (e : Converges F E)
    {q : Probe} (hq : D.upper q) : E.upper q := by
  obtain ⟨r,rq,hr⟩ := (D.upperRounded q).mp hq
  cases E.located rq with
  | inr hit => exact hit
  | inl below =>
    obtain ⟨x,rx,xr⟩ := both F (e.1 r below) (d.2 r hr)
    exact False.elim (Probe.asymmetric rx xr)

/-- Any other rounded located cut to which the same observations converge
agrees on every signed rational probe, on both sides. -/
theorem unique {D : Cut} (h : Converges F D) (p : Probe) :
    (D.lower p ↔ (limit F).lower p) ∧ (D.upper p ↔ (limit F).upper p) :=
  ⟨⟨lower_inclusion F h (converges F),lower_inclusion F (converges F) h⟩,
   ⟨upper_inclusion F h (converges F),upper_inclusion F (converges F) h⟩⟩

/-- Equivalent unreduced presentations of either sign give identical tests. -/
def Probe.same : Probe → Probe → Prop
  | .negative a _, .negative b _ => a.num*b.den = b.num*a.den
  | .nonnegative a, .nonnegative b => a.num*b.den = b.num*a.den
  | .negative _ _, .nonnegative _ => False
  | .nonnegative _, .negative _ _ => False

private theorem weakEq {a b : Nat} (h : a=b) : a≤b := h ▸ Nat.le_refl a

private theorem fraction_lower_congr {p q : Fraction} (same : p.num*q.den=q.num*p.den)
    (hit : Lower F p) : Lower F q := by
  obtain ⟨r,pr,observed⟩ := hit
  exact ⟨r,Fraction.le_lt (weakEq same.symm : q.le p) pr,observed⟩

private theorem fraction_upper_congr {p q : Fraction} (same : p.num*q.den=q.num*p.den)
    (hit : Upper F p) : Upper F q := by
  obtain ⟨r,rp,observed⟩ := hit
  exact ⟨r,Fraction.lt_le rp (weakEq same : p.le q),observed⟩

theorem equivalent_probes {p q : Probe} (same : p.same q) :
    ((limit F).lower p ↔ (limit F).lower q) ∧ ((limit F).upper p ↔ (limit F).upper q) := by
  cases p <;> cases q
  · exact ⟨Iff.rfl,Iff.rfl⟩
  · exact False.elim same
  · exact False.elim same
  · exact ⟨⟨fraction_lower_congr F same,fraction_lower_congr F (Eq.symm same)⟩,
           ⟨fraction_upper_congr F same,fraction_upper_congr F (Eq.symm same)⟩⟩

/-- Direct readout of a strict lower probe using a strict observable margin. -/
theorem observed_lower (p : Fraction) : (limit F).lower (.nonnegative p) ↔
    ∃ r, p.lt r ∧ Eventually F (fun y => r.lt y) := by
  constructor
  · rintro ⟨b,pb,U,all⟩
    obtain ⟨r,pr,rb⟩ := Fraction.between pb
    exact ⟨r,pr,U,fun y hy => Fraction.lt_le rb (all y hy)⟩
  · rintro ⟨r,pr,U,all⟩
    exact ⟨r,pr,U,fun y hy => Nat.le_of_lt (all y hy)⟩

end Edition.FilterReal
#print axioms Edition.FilterReal.located
#print axioms Edition.FilterReal.limit
#print axioms Edition.FilterReal.converges
#print axioms Edition.FilterReal.unique
#print axioms Edition.FilterReal.equivalent_probes
#print axioms Edition.FilterReal.observed_lower
