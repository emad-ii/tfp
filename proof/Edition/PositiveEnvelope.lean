import Edition.BoundaryEnvelope

set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Edition.PositiveEnvelope
open Optimization RealKLExtension InteriorKL MixedFace SmoothingLimit BoundaryEnvelope
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

def InteriorPath (L : List X) (Q : Nat → X → Nat) : Prop :=
  ∀ k i, i∈L → 0<Q k i

/-- Envelope when every input stage must lie in the open simplex. -/
def InteriorEnvelope {L : List X} (q p : LawName L) (m n : Nat) : Prop :=
  ∃ a b : Nat, 0<b ∧ m*b<a*n ∧
  ∀ (Q P : Nat → X → Nat) (hQ : ∀ k, 0<sumMass L (Q k)) (hP : ∀ k, 0<sumMass L (P k)),
    Represents L q Q → Represents L p P → InteriorPath L Q → InteriorPath L P →
    ∃ T, ∀ k, T≤k → Clears L (Q k) (P k) (hQ k) (hP k) a b

def Upper (v : RealName) (m n : Nat) : Prop :=
  ∃ a b : Nat, 0<b ∧ a*n<m*b ∧ ∃ T, ∀ k, T≤k → b*v.num k ≤ a*v.den k

private theorem lc (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc,Nat.mul_comm a b,mul_assoc]

private theorem upper_disjoint {m n a b D d : Nat} (bp : 0<b)
    (gap : a*n<m*b) (upper : b*d ≤ a*D) (hit : m*D<n*d) : False := by
  have contradiction : (m*b)*D < (a*n)*D := calc
    _ = (m*D)*b := by
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
    _ < (n*d)*b := Nat.mul_lt_mul_of_pos_right hit bp
    _ = n*(b*d) := by rw [mul_assoc,Nat.mul_comm d b]
    _ ≤ n*(a*D) := Nat.mul_le_mul_left _ upper
    _ = _ := by rw [Nat.mul_comm a n,mul_assoc]
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_right D (Nat.le_of_lt gap)) contradiction

private theorem reversed {L : List X} {q r : LawName L} (h : Represents L q r.counts) :
    Represents L r q.counts := by
  intro H
  obtain ⟨T,t⟩ := h H
  refine ⟨T,fun k hk E => ?_⟩
  have g := t k hk E
  exact ⟨(Nat.mul_comm (sumMass L (q.counts k)) (sumMass L (r.counts k))) ▸ g.2,(Nat.mul_comm (sumMass L (q.counts k)) (sumMass L (r.counts k))) ▸ g.1⟩

private theorem compose {L : List X} (o z : LawName L) (Q : Nat → X → Nat)
    (oz : Represents L o z.counts) (zQ : Represents L z Q) : Represents L o Q :=
  CommonNames.represents_from_common L z o Q (reversed oz) zQ

private theorem length_pos (L : List X) (q : X → Nat) (hq : 0<sumMass L q) : 0<L.length := by
  cases L with
  | nil => exact False.elim (Nat.lt_irrefl _ hq)
  | cons _ _ => exact Nat.zero_lt_succ _

def path {L : List X} (q : LawName L) (k : Nat) := SmoothingChannel.smooth L k (q.counts k)

theorem interior {L : List X} (q : LawName L) : InteriorPath L (path q) :=
  fun k _ _ => Nat.lt_of_lt_of_le (q.positive k) (Nat.le_add_left _ _)
theorem path_total {L : List X} (q : LawName L) (k : Nat) : 0<sumMass L (path q k) :=
  (SmoothingChannel.smoothTotal L k _).symm ▸ Nat.mul_pos
    (Nat.mul_pos (Nat.zero_lt_succ _) (length_pos L _ (q.positive k))) (q.positive k)

def pathBits {U V : List X} (z : Face U V) (k : Nat) : RationalKL.BitValue :=
  RationalKL.finiteValue (U++V) (path z.q k) (path z.p k) (path_total z.q k) (path_total z.p k)
    ((cost_finite_iff _ _ _ (path_total z.q k)).mpr (fun i hi _ => interior z.p k i hi))

theorem path_evaluate {U V : List X} (z : Face U V) (k : Nat) :
    RationalKL.evaluate (U++V) (path z.q k) (path z.p k) (path_total z.q k) (path_total z.p k) =
      some (pathBits z k) :=
  dite_eq_left ((cost_finite_iff _ _ _ (path_total z.q k)).mpr (fun i hi _ => interior z.p k i hi))

theorem path_dominated [DecidableEq X] {U V : List X} (ld : (U++V).Nodup) (z : Face U V) (k m n : Nat) :
    LogOrder.lowerCut (pathBits z k) m n → LogOrder.lowerCut (actual z k) m n :=
  SmoothingChannel.raw_cut _ ld (length_pos _ _ (z.q.positive k)) k _ _ (z.q.positive k) (z.p.positive k)
    ((cost_finite_iff _ _ _ (z.q.positive k)).mpr (supported z k)) (path_total z.q k) (path_total z.p k)
    ((cost_finite_iff _ _ _ (path_total z.q k)).mpr (fun i hi _ => interior z.p k i hi)) m n

theorem recovery_upper [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U) (ud : U.Nodup)
    (ld : (U++V).Nodup) (z : Face U V) (m n : Nat) (h : Upper (MixedKL.value apart ud z) m n) :
    ∃ T, ∀ k, T≤k → ¬LogOrder.lowerCut (pathBits z k) m n := by
  obtain ⟨a,b,bp,gap,T,t⟩ := h
  refine ⟨T,fun k hk hit => ?_⟩
  have raw := path_dominated ld z k m n hit
  have digit := BoundaryEnvelope.cut_under_digit _ _ _ _ _ _ m n k raw
  exact upper_disjoint bp gap (t k hk) digit

private theorem rd (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b),Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
private theorem al (a b c : Nat) : a+(b+c)=b+(a+c) := by rw [←Nat.add_assoc,Nat.add_comm a b,Nat.add_assoc]

private theorem fractions {k h N l z e : Nat} (size : z≤N) (count : e≤l) (late : h≤k+1) :
    CloseFraction h z N (k*l*z+N*e) ((k+1)*l*N) := by
  let c := k*l*z*N*h
  let t := N*((k+1)*l*N)
  have lform : z*((k+1)*l*N)*h=c+z*l*N*h := by
    dsimp only [c]
    conv => lhs; simp only [rd,Nat.mul_add,Nat.one_mul,Nat.mul_one,mul_assoc,lc,Nat.mul_comm,Nat.add_comm]
    all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm,Nat.add_comm]
  have rform : (k*l*z+N*e)*N*h = c+N*e*N*h := by
    dsimp only [c]
    rw [rd,rd]
  have bound₁ : z*l*N*h≤t := calc
    _ ≤ N*l*N*(k+1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)) late
    _ = _ := by
      dsimp only [t]
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
  have bound₂ : N*e*N*h≤t := calc
    _ ≤ N*l*N*(k+1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)) late
    _ = _ := by
      dsimp only [t]
      conv => lhs; simp only [mul_assoc,lc,Nat.mul_comm]
      all_goals conv => rhs; simp only [mul_assoc,lc,Nat.mul_comm]
  change _ ≤ _+t ∧ _ ≤ _+t
  rw [lform,rform]
  exact ⟨Nat.le_trans (Nat.add_le_add_left bound₁ c) (Nat.add_le_add_right (Nat.le_add_right _ _) t),
    Nat.le_trans (Nat.add_le_add_left bound₂ c) (Nat.add_le_add_right (Nat.le_add_right _ _) t)⟩

private theorem event (L : List X) (q : X → Nat) (E : X → Bool) (k : Nat) :
    eventMass L E (SmoothingChannel.smooth L k q) =
      k*L.length*eventMass L E q+sumMass L q*eventMass L E (fun _ => 1) := by
  unfold eventMass
  apply Eq.trans _ (SmoothingChannel.linearMass L _ _ _ _)
  apply FaceNames.congrSum
  intro i _
  cases eqn : E i with
  | false => rfl
  | true => change k*L.length*q i + sumMass L q = _ + sumMass L q*1
            rw [Nat.mul_one]
            rfl

/-- The concrete positive paths use shared replacement weight 1/(k+1).
The event estimate also applies if the two original names have unrelated grids. -/
theorem represents_path {L : List X} (q : LawName L) : Represents L q (path q) := by
  intro h
  refine ⟨h,fun k hk E => ?_⟩
  change CloseFraction h _ _ (eventMass L E (SmoothingChannel.smooth L k _)) (sumMass L (SmoothingChannel.smooth L k _))
  rw [SmoothingChannel.smoothTotal,event]
  exact fractions (event_le_total L E _) ((SmoothingChannel.ones L) ▸ event_le_total L E (fun _=>1)) (Nat.le_trans hk (Nat.le_succ k))

theorem recovery_lower [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U) (ud : U.Nodup)
    (ld : (U++V).Nodup) (z : Face U V) (m n : Nat) (h : Lower (MixedKL.value apart ud z) m n) :
    ∃ T, ∀ k, T≤k → LogOrder.lowerCut (pathBits z k) m n := by
  obtain ⟨T,t⟩ := liminf apart ud ld z m n h _ _ (path_total z.q) (path_total z.p)
    (represents_path z.q) (represents_path z.p)
  refine ⟨T,fun k hk => ?_⟩
  rcases t k hk with top|⟨v,ev,cut⟩
  · rw [path_evaluate z k] at top
    cases top
  · cases Option.some.inj ((path_evaluate z k).symm.trans ev)
    exact cut

/-- The positive-simplex restriction has exactly the same lower envelope.
The converse uses an explicit positive sequence of the two independent input
laws, and the actual finite channel inequality back to their face readings. -/
theorem exact [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U) (ud : U.Nodup)
    (ld : (U++V).Nodup) (q p : LawName (U++V)) (z : Face U V)
    (hqz : Represents (U++V) q z.q.counts) (hpz : Represents (U++V) p z.p.counts) (m n : Nat) :
    Lower (MixedKL.value apart ud z) m n ↔ InteriorEnvelope q p m n := by
  constructor
  · intro h
    obtain ⟨a,b,bp,sep,all⟩ := (BoundaryEnvelope.exact apart ud ld q p z hqz hpz m n).mp h
    exact ⟨a,b,bp,sep,fun Q P hQ hP cq cp _ _ => all Q P hQ hP cq cp⟩
  · rintro ⟨a,b,bp,sep,all⟩
    obtain ⟨T,t⟩ := all _ _ (path_total z.q) (path_total z.p)
      (compose q z.q _ hqz (represents_path z.q)) (compose p z.p _ hpz (represents_path z.p))
      (interior z.q) (interior z.p)
    refine ⟨a,b,bp,sep,T,fun k hk => ?_⟩
    rcases t k hk with top|⟨v,ev,cut⟩
    · rw [path_evaluate z k] at top
      cases top
    · cases Option.some.inj ((path_evaluate z k).symm.trans ev)
      exact Nat.le_of_lt (cut_under_digit _ _ _ _ _ _ a b k (path_dominated ld z k a b cut))

private theorem initialDistinct (U V : List X) (h : (U++V).Nodup) : U.Nodup := by
  induction U with
  | nil => exact .nil
  | cons x xs ih =>
    cases h with
    | cons apart rest => exact .cons (fun j hj => apart j (List.mem_append_left V hj)) (ih rest)

/-- Original closed-simplex finite branch in the histogram law-name carrier.
The charged-cell and vanishing-complement witnesses construct the face
representative and an independently represented strictly positive recovery
path. All its old-evaluator scores enter every lower/upper neighborhood. -/
theorem finite_branch [DecidableEq X] {U V : List X} (apart : ∀ i∈V,i∉U)
    (ld : (U++V).Nodup) (x : X) (live : x∈U) (q p : LawName (U++V))
    (qpos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) q.counts)
    (ppos : ∀ i∈U, PositiveLimit (U++V) (fun j => decide (j=i)) p.counts)
    (qnull : ∀ h, ∃ T, ∀ k, T≤k → sumMass V (q.counts k)*h ≤ sumMass (U++V) (q.counts k)) :
    ∃ (z : Face U V) (v : RealName),
      Represents (U++V) q (path z.q) ∧ Represents (U++V) p (path z.p) ∧
      InteriorPath (U++V) (path z.q) ∧ InteriorPath (U++V) (path z.p) ∧
      (∀ m n, Lower v m n ↔ InteriorEnvelope q p m n) ∧
      (∀ m n, Lower v m n ↔ LowerEnvelope q p m n) ∧
      (∀ m n, Lower v m n → ∃ T, ∀ k, T≤k → LogOrder.lowerCut (pathBits z k) m n) ∧
      (∀ m n, Upper v m n → ∃ T, ∀ k, T≤k → ¬LogOrder.lowerCut (pathBits z k) m n) := by
  obtain ⟨z,zq,zp,_,_⟩ := FaceRecovery.prepare apart ld x live q p qpos ppos qnull
  let ud := initialDistinct U V ld
  exact ⟨z,MixedKL.value apart ud z,compose q z.q _ zq (represents_path z.q),
    compose p z.p _ zp (represents_path z.p),interior z.q,interior z.p,exact apart ud ld q p z zq zp,
    BoundaryEnvelope.exact apart ud ld q p z zq zp,recovery_lower apart ud ld z,recovery_upper apart ud ld z⟩

/-- An exhibited charged/reference-null event makes every finite rational
strict lower threshold of the positive-interior envelope hold. -/
theorem infinite_branch (L : List X) (q p : LawName L) (E : X → Bool)
    (charged : PositiveLimit L E q.counts) (null : NullLimit L E p.counts) (m n : Nat) (np : 0<n) :
    InteriorEnvelope q p m n := by
  refine ⟨m+1,1,Nat.zero_lt_one,?_,fun Q P hQ hP cq cp _ pos => ?_⟩
  · rw [Nat.mul_one]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ np)
  · have finite k := (cost_finite_iff L (Q k) (P k) (hQ k)).mpr (fun i hi _ => pos k i hi)
    obtain ⟨T,t⟩ := named_unsupported_liminf L q p E charged null Q P cq cp hQ hP finite (m+1)
    exact ⟨T,fun k hk => Or.inr ⟨_,dite_eq_left (finite k),t k hk⟩⟩

end Edition.PositiveEnvelope
#print axioms Edition.PositiveEnvelope.finite_branch
#print axioms Edition.PositiveEnvelope.infinite_branch
#print axioms Edition.PositiveEnvelope.represents_path
#print axioms Edition.PositiveEnvelope.recovery_lower
#print axioms Edition.PositiveEnvelope.exact
#print axioms Edition.PositiveEnvelope.recovery_upper
