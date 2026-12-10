import Edition.RealKLExtension

set_option genInjectivity false
set_option linter.unusedSimpArgs false

namespace Edition.HardEvidenceProjection
open Optimization RealKLExtension
open Arithmetic (mul_assoc)
universe u
variable {X : Type u}

def restrict (E : X → Bool) (p : X → Nat) (i : X) := if E i then p i else 0

def Face (L : List X) (E : X → Bool) (q : X → Nat) : Prop :=
  0<sumMass L q ∧ ∀ i, i∈L → E i=false → q i=0

def ReadsLE (a b : RationalKL.BitValue) : Prop :=
  ∀ m n, LogOrder.lowerCut a m n → LogOrder.lowerCut b m n

def eventValue (L : List X) (E : X → Bool) (p : X → Nat) (he : 0<eventMass L E p) :
    RationalKL.BitValue :=
  ⟨1,Nat.zero_lt_one,LogReal.minusLogTwo ⟨eventMass L E p,sumMass L p,he,event_le_total L E p⟩⟩

private theorem on_event (L : List X) (E : X → Bool) (q p : X → Nat)
    (face : ∀ i, i∈L → E i=false → q i=0) :
    weightProduct L q p = weightProduct L q (restrict E p) := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change p i^q i*_ = restrict E p i^q i*_
    rw [ih (fun j hj => face j (.tail _ hj))]
    cases e : E i with
    | false => rw [face i (.head _) e]; rfl
    | true => unfold restrict; rw [e]; rfl

private theorem powOne (n : Nat) : n^1=n := Nat.one_mul _

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]

/-- Removing the fixed prior mass outside the event translates every finite
comparison by the same event surprise. These two ratios need no division. -/
private theorem comparison (L : List X) (E : X → Bool) (q p : X → Nat) (face : Face L E q)
    (hp : 0<sumMass L p) (he : 0<eventMass L E p) (fin : (cost L q p).finite) :
    let a := RationalKL.finiteValue L q p face.1 hp fin
    let b := eventValue L E p he
    (ReadsLE b a ↔ (cost L q (restrict E p)).denominator ≤ (cost L q (restrict E p)).numerator) ∧
    (ReadsLE a b ↔ (cost L q (restrict E p)).numerator ≤ (cost L q (restrict E p)).denominator) := by
  let K := (sumMass L p)^(sumMass L q)
  have pk : 0<K := Nat.pow_pos hp
  let n := (cost L q (restrict E p)).numerator
  let d := (cost L q (restrict E p)).denominator
  have den : (cost L q p).denominator=d := congrArg (· * (sumMass L q)^(sumMass L q)) (on_event L E q p face.2)
  have num : (cost L q p).numerator * (eventMass L E p)^(sumMass L q) = K*n := by
    change (weightProduct L q q*K)*(eventMass L E p)^_ = K*(weightProduct L q q*(eventMass L E p)^_)
    rw [mul_assoc,lc]
  have mulLE {x y : Nat} : K*x ≤ K*y ↔ x≤y :=
    ⟨fun v => Nat.le_of_mul_le_mul_left v pk, Nat.mul_le_mul_left _⟩
  constructor
  · apply (LogOrder.bit_order_iff _ _ _ _ Nat.zero_lt_one face.1).trans
    change K*(cost L q p).denominator^1 ≤ (cost L q p).numerator^1*(eventMass L E p)^_ ↔ d≤n
    rw [powOne,powOne,den,num]
    exact mulLE
  · apply (LogOrder.bit_order_iff _ _ _ _ face.1 Nat.zero_lt_one).trans
    change (cost L q p).numerator^1*(eventMass L E p)^_ ≤ K*(cost L q p).denominator^1 ↔ n≤d
    rw [powOne,powOne,den,num]
    exact mulLE

theorem event_lower (L : List X) (E : X → Bool) (q p : X → Nat) (face : Face L E q)
    (hp : 0<sumMass L p) (he : 0<eventMass L E p) (fin : (cost L q p).finite) :
    ReadsLE (eventValue L E p he) (RationalKL.finiteValue L q p face.1 hp fin) :=
  (comparison L E q p face hp he fin).1.mpr (RationalGibbs.cost_nonneg _ _ _ face.1 he)

theorem hits_minimum_iff (L : List X) (E : X → Bool) (q p : X → Nat) (face : Face L E q)
    (hp : 0<sumMass L p) (he : 0<eventMass L E p) (fin : (cost L q p).finite) :
    ReadsLE (RationalKL.finiteValue L q p face.1 hp fin) (eventValue L E p he) ↔
      sameLaw L q (restrict E p) := by
  apply (comparison L E q p face hp he fin).2.trans
  have g := RationalGibbs.cost_nonneg L q (restrict E p) face.1 he
  have eq := RationalGibbs.cost_eq_one_iff L q (restrict E p) face.1 he
  constructor
  · intro rev
    exact ⟨face.1,he,fun i hi => (Nat.mul_comm _ _).trans (((eq.mp (Nat.le_antisymm g rev)) i hi).trans (Nat.mul_comm _ _))⟩
  · intro same
    exact Nat.le_of_eq (eq.mpr (fun i hi => (Nat.mul_comm _ _).trans ((same.2.2 i hi).trans (Nat.mul_comm _ _)))).symm

private theorem witness_face (L : List X) (E : X → Bool) (p : X → Nat) (he : 0<eventMass L E p) :
    Face L E (restrict E p) := by
  refine ⟨he,?_⟩
  intro i _ off
  unfold restrict
  rw [off]
  rfl

private theorem witness_finite (L : List X) (E : X → Bool) (p : X → Nat) (he : 0<eventMass L E p) :
    (cost L (restrict E p) p).finite := by
  apply (cost_finite_iff _ _ _ he).mpr
  intro i _ active
  change 0 < (if E i then p i else 0) at active
  cases e : E i with
  | true => rw [e] at active; exact active
  | false => rw [e] at active; exact False.elim (Nat.lt_irrefl 0 active)

theorem conditioned_attains (L : List X) (E : X → Bool) (p : X → Nat)
    (he : 0<eventMass L E p) : NormalizedOpt L p (Face L E) (restrict E p) := by
  have hp := Nat.lt_of_lt_of_le he (event_le_total L E p)
  have self := witness_face L E p he
  have sf := witness_finite L E p he
  have back := (hits_minimum_iff L E _ p self hp he sf).mpr ⟨he, he,fun _ _ => rfl⟩
  exact (LogOrder.normalized_opt_iff L p hp (Face L E) (fun _ h => h.1) _).mpr
    ⟨self,sf,fun q hq fq m n hit => event_lower L E q p hq hp he fq m n (back m n hit)⟩

/-- Equality means equality of probabilities on the listed atoms. All
count presentations of the conditioned law are retained. -/
theorem optimizer_iff (L : List X) (E : X → Bool) (p q : X → Nat) (he : 0<eventMass L E p) :
    NormalizedOpt L p (Face L E) q ↔ sameLaw L q (restrict E p) := by
  have hp := Nat.lt_of_lt_of_le he (event_le_total L E p)
  have self := witness_face L E p he
  have sf := witness_finite L E p he
  constructor
  · intro opt
    obtain ⟨face,fin,minimal⟩ := (LogOrder.normalized_opt_iff L p hp (Face L E) (fun _ h => h.1) q).mp opt
    exact (hits_minimum_iff L E q p face hp he fin).mp
      (fun m n hit => (hits_minimum_iff L E _ p self hp he sf).mpr ⟨he,he,fun _ _ => rfl⟩ m n
        (minimal _ self sf m n hit))
  · intro same
    have face : Face L E q := by
      refine ⟨same.1,?_⟩
      intro i hi off
      have cross := same.2.2 i hi
      rw [self.2 i hi off,Nat.mul_zero] at cross
      exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (c:=sumMass L (restrict E p))
        (Nat.mul_zero (sumMass L (restrict E p)) ▸ Nat.le_of_eq cross) he) (Nat.zero_le _)
    exact (normalized_opt_same_law L p q (restrict E p) (Face L E) same ⟨fun _ => self,fun _ => face⟩).mpr
      (conditioned_attains L E p he)

/-- Section 11.3 on a prescribed support, including its unique normalized
probabilities and a concrete attaining count table. -/
theorem counting_maxent_iff (L : List X) (E : X → Bool) (q : X → Nat)
    (len : 0<L.length) (he : 0<eventMass L E (fun _ => 1)) :
    NormalizedMax L (Face L E) q ↔ sameLaw L q (restrict E (fun _ => 1)) :=
  (normalized_counting_opt_iff L (Face L E) q (fun _ h => h.1) len).symm.trans
    (optimizer_iff L E _ q he)


private theorem positive_cell (L : List X) (q : X → Nat) :
    0<sumMass L q ↔ ∃ i, i∈L ∧ 0<q i := by
  induction L with
  | nil => exact ⟨fun h => False.elim (Nat.lt_irrefl 0 h),fun ⟨_,h,_⟩ => nomatch h⟩
  | cons i xs ih =>
    constructor
    · intro pos
      cases e : q i with
      | zero =>
        change 0<q i+sumMass xs q at pos
        rw [e,Nat.zero_add] at pos
        obtain ⟨j,hj,jp⟩ := ih.mp pos
        exact ⟨j,.tail _ hj,jp⟩
      | succ n => exact ⟨i,.head _,e ▸ Nat.zero_lt_succ _⟩
    · rintro ⟨j,hj,hp⟩
      cases hj with
      | head => exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
      | tail _ h => exact Nat.lt_of_lt_of_le (ih.mpr ⟨j,h,hp⟩) (Nat.le_add_left _ _)

private theorem inside_pos (L : List X) (E : X → Bool) (q : X → Nat) :
    0<eventMass L E q ↔ ∃ i, i∈L ∧ E i=true ∧ 0<q i := by
  apply (positive_cell L (restrict E q)).trans
  constructor
  · rintro ⟨i,hi,pos⟩
    change 0<(if E i then q i else 0) at pos
    cases e : E i with
    | false => rw [e] at pos; exact False.elim (Nat.lt_irrefl 0 pos)
    | true => rw [e] at pos; exact ⟨i,hi,e,pos⟩
  · rintro ⟨i,hi,atE,pos⟩
    refine ⟨i,hi,?_⟩
    change 0<(if E i then q i else 0)
    rw [ite_eq_left atE]
    exact pos

private theorem face_cell (L : List X) (E : X → Bool) (q : X → Nat) (h : Face L E q) :
    ∃ i, i∈L ∧ E i=true ∧ 0<q i := by
  obtain ⟨i,hi,pos⟩ := (positive_cell L q).mp h.1
  cases e : E i with
  | true => exact ⟨i,hi,e,pos⟩
  | false => exact False.elim (Nat.lt_irrefl 0 (h.2 i hi e ▸ pos))

theorem feasible_iff (L : List X) (E : X → Bool) :
    (∃ q, Face L E q) ↔ ∃ i, i∈L ∧ E i=true := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨i,hi,he,_⟩ := face_cell L E q hq
    exact ⟨i,hi,he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,witness_face L E (fun _ => 1) ((inside_pos _ _ _).mpr ⟨i,hi,he,Nat.zero_lt_one⟩)⟩

theorem finite_feasible_iff (L : List X) (E : X → Bool) (p : X → Nat) :
    (∃ q, Face L E q ∧ (cost L q p).finite) ↔ 0<eventMass L E p := by
  constructor
  · rintro ⟨q,hq,fin⟩
    obtain ⟨i,hi,ei,qi⟩ := face_cell L E q hq
    exact (inside_pos _ _ _).mpr ⟨i,hi,ei,(cost_finite_iff L q p hq.1).mp fin i hi qi⟩
  · intro he
    exact ⟨_,witness_face L E p he,witness_finite L E p he⟩

theorem attainment_iff (L : List X) (E : X → Bool) (p : X → Nat) :
    (∃ q, NormalizedOpt L p (Face L E) q) ↔ 0<eventMass L E p := by
  constructor
  · rintro ⟨q,hq,fin,_⟩
    exact (finite_feasible_iff L E p).mp ⟨q,hq,fin⟩
  · exact fun he => ⟨_,conditioned_attains L E p he⟩

/-- On every event H the returned numerator counts E ∩ H, with the
normalizer precisely the original mass of E. -/
theorem event_reading (L : List X) (E H : X → Bool) (p : X → Nat) :
    eventMass L H (restrict E p)=eventMass L (fun i => E i && H i) p ∧
    sumMass L (restrict E p)=eventMass L E p := by
  refine ⟨?_,rfl⟩
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change (if H i then restrict E p i else 0)+eventMass xs H (restrict E p) = (if E i && H i then p i else 0)+eventMass xs (fun i => E i && H i) p
    rw [ih]
    unfold restrict
    cases E i <;> cases H i <;> rfl

end Edition.HardEvidenceProjection

#print axioms Edition.HardEvidenceProjection.restrict
#print axioms Edition.HardEvidenceProjection.Face
#print axioms Edition.HardEvidenceProjection.ReadsLE
#print axioms Edition.HardEvidenceProjection.eventValue
#print axioms Edition.HardEvidenceProjection.event_lower
#print axioms Edition.HardEvidenceProjection.hits_minimum_iff
#print axioms Edition.HardEvidenceProjection.conditioned_attains
#print axioms Edition.HardEvidenceProjection.optimizer_iff
#print axioms Edition.HardEvidenceProjection.counting_maxent_iff
#print axioms Edition.HardEvidenceProjection.feasible_iff
#print axioms Edition.HardEvidenceProjection.finite_feasible_iff
#print axioms Edition.HardEvidenceProjection.attainment_iff
#print axioms Edition.HardEvidenceProjection.event_reading
