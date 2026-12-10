import Edition.MarkedAccounting
import Edition.HardEvidenceProjection

set_option genInjectivity false
namespace Edition.MarkedHardPartition
open OperationalReadout ReadoutAccountingComposition Optimization RealKLExtension
open HardEvidenceProjection (restrict)
universe u v w
variable {E : Type u} {T : Type v} {S : Type w} {X : Type}
variable {B : Events E} {zero top : S} {join : S → S → S → Prop} {op : S → S → S}
variable {R : Raw (K:=T) B zero top join op}

private def reading (s : Scale R) (c : T) (a : E) : Nat := s.units c (R.read c a)

def counts (s : Scale R) (c : T) (cell : X → E) (i : X) : Nat := reading s c (cell i)

private theorem measured_add (s : Scale R) (c : T) (a b : E) (h : B.disjoint a b) :
    reading s c (B.union a b)=reading s c a+reading s c b :=
  s.add c a b (R.disjointRead c a b h)

private theorem partition_sum (s : Scale R) (c : T) (cell : X → E) {L : List X} {a : E}
    (tree : Partition B cell L a) : sumMass L (counts s c cell)=reading s c a := by
  induction tree with
  | one i => exact Nat.add_zero _
  | cons i tail dis ih =>
    exact (congrArg (reading s c (cell i)+·) ih).trans (measured_add s c _ _ dis).symm

theorem top_total (s : Scale R) (c : T) (cell : X → E) (L : List X) (cover : Partition B cell L B.top) :
    sumMass L (counts s c cell)=s.units c top :=
  (partition_sum s c cell cover).trans (congrArg (s.units c) (R.topRead c))

private theorem filter_sum (L : List X) (sel : X → Bool) (q : X → Nat) :
    eventMass L sel q = sumMass (L.filter sel) q := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    change (if sel i then q i else 0)+eventMass xs sel q = sumMass ((i::xs).filter sel) q
    cases eqn : sel i with
    | true => rw [List.filter_cons_of_pos eqn,ite_eq_left rfl]; exact congrArg (q i+·) ih
    | false => rw [List.filter_cons_of_neg (fun h=>Bool.noConfusion (h.symm.trans eqn)),
          ite_eq_right Bool.noConfusion,Nat.zero_add]; exact ih

/-- The marked mass is an exact sum from the original event partition.
No restriction or support law for the reached distribution is a premise. -/
theorem eventMass_eq (s : Scale R) (c : T) (cell : X → E) (L : List X) (sel : X → Bool)
    {a : E} (marked : Partition B cell (L.filter sel) a) :
    eventMass L sel (counts s c cell) = s.units c (R.read c a) :=
  (filter_sum _ _ _).trans (partition_sum s c cell marked)

private theorem cap (s : Scale R) (c : T) (a b : E) : reading s c (B.meet a b) ≤ reading s c b := by
  obtain ⟨r,rd,ru,_,_⟩ := B.decomposeUnion a b
  calc
    _ ≤ reading s c (B.meet a b)+reading s c r := Nat.le_add_right _ _
    _ = _ := (measured_add s c _ _ rd).symm.trans (congrArg (reading s c) ru)

private theorem cancelLeft {n x y : Nat} (h : n+x=n+y) : x=y :=
  Nat.le_antisymm (Nat.le_of_not_lt fun bad => Nat.ne_of_lt (Nat.add_lt_add_left bad n) h.symm)
    (Nat.le_of_not_lt fun bad => Nat.ne_of_lt (Nat.add_lt_add_left bad n) h)

private theorem cancelRight {n x y : Nat} (h : x+n=y+n) : x=y :=
  cancelLeft ((Nat.add_comm n x).trans (h.trans (Nat.add_comm y n)))

private theorem disjoint_zero (s : Scale R) (c : T) (a b : E) (h : B.disjoint a b) :
    reading s c (B.meet a b) = 0 := by
  obtain ⟨r,rd,ru,ad,au⟩ := B.decomposeUnion a b
  have same : reading s c r = reading s c b := by
    apply cancelLeft (n:=reading s c a)
    exact (measured_add s c a r ad).symm.trans ((congrArg (reading s c) au).trans (measured_add s c a b h))
  have eqn : reading s c (B.meet a b) + reading s c r = 0+reading s c r :=
    (measured_add s c _ _ rd).symm.trans ((congrArg (reading s c) ru).trans
      (same.symm.trans (Nat.zero_add _).symm))
  exact cancelRight eqn

private theorem meet_self (s : Scale R) (c : T) (a : E) : reading s c (B.meet a a)=reading s c a := by
  have distribute := congrArg (reading s c) (B.distribute a a (B.complement a))
  rw [B.unionComplement,B.meetTop,measured_add s c _ _ (B.disjointMeet (B.disjointComplement a) a),
    disjoint_zero s c _ _ (B.disjointComplement a),Nat.add_zero] at distribute
  exact distribute.symm

private theorem meet_partition (cell : X → E) {L : List X} {a : E}
    (tree : Partition B cell L a) (z : E) :
    Partition B (fun i=>B.meet z (cell i)) L (B.meet z a) := by
  induction tree with
  | one i => exact .one i
  | cons i tail dis ih =>
    rw [B.distribute]
    exact .cons i ih (B.disjointMeet dis z)

private theorem sum_le (L : List X) (q p : X → Nat) (le : ∀ i∈L, q i≤p i) :
    sumMass L q ≤ sumMass L p := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (le i (.head _)) (ih fun j hj=>le j (.tail _ hj))

private theorem each {L : List X} {q p : X → Nat} (le : ∀ i∈L, q i≤p i)
    (heq : sumMass L q=sumMass L p) : ∀ i∈L, q i=p i := by
  induction L with
  | nil => exact fun _ hi => nomatch hi
  | cons x xs ih =>
    have h := le x (.head _)
    have rest := fun j (hj : j∈xs) => le j (.tail _ hj)
    have total := sum_le xs q p rest
    change q x + sumMass xs q=p x+sumMass xs p at heq
    have head : q x=p x := Nat.le_antisymm h (Nat.le_of_not_lt (fun lt =>
      Nat.not_lt_of_ge (Nat.le_of_eq heq.symm) (Nat.add_lt_add_of_lt_of_le lt total)))
    rw [head] at heq
    intro i hi
    cases hi with
    | head => exact head
    | tail _ hm => exact ih rest (cancelLeft heq) i hm

/-- The full original partition measures the joints. On the selected tree
their sum exhausts the marked mass. Positivity forces the coordinate identity,
including zero in every omitted cell. -/
theorem joint_eq_restrict (s : Scale R) (c : T) (cell : X → E) (L : List X) (sel : X → Bool)
    (cover : Partition B cell L B.top) {a : E} (marked : Partition B cell (L.filter sel) a) :
    ∀ i∈L, s.units c (R.read c (B.meet a (cell i))) = restrict sel (counts s c cell) i := by
  let joint := counts s c (fun i=>B.meet a (cell i))
  let prior := counts s c cell
  have sj : eventMass L sel joint = reading s c a :=
    (eventMass_eq s c _ L sel (meet_partition cell marked a)).trans (meet_self s c a)
  have sp : eventMass L sel prior = reading s c a := eventMass_eq s c cell L sel marked
  have all : sumMass L joint = reading s c a :=
    (partition_sum s c _ (meet_partition cell cover a)).trans (congrArg (reading s c) (B.meetTop a))
  have inside : ∀ i∈L, restrict sel joint i=restrict sel prior i := by
    apply each _ (sj.trans sp.symm)
    intro i _
    change (if sel i then joint i else 0)≤(if sel i then prior i else 0)
    cases sel i
    · exact Nat.le_refl _
    · exact cap s c a (cell i)
  have fixed : ∀ i∈L, restrict sel joint i=joint i := by
    apply each _ (sj.trans all.symm)
    intro i _
    change (if sel i then joint i else 0)≤joint i
    cases sel i
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  exact fun i hi => (fixed i hi).symm.trans (inside i hi)

theorem reached_sameLaw (s : Scale R) (c : T) (z : Mark R c) (cell : X → E)
    (L : List X) (sel : X → Bool) (cover : Partition B cell L B.top)
    (marked : Partition B cell (L.filter sel) z.val) :
    sameLaw L (counts s (R.after c z.val z.property) cell) (restrict sel (counts s c cell)) := by
  let next := R.after c z.val z.property
  have sumAfter : sumMass L (counts s next cell)=s.units next top :=
    (partition_sum s next cell cover).trans (congrArg (s.units next) (R.topRead next))
  have sumOn : sumMass L (restrict sel (counts s c cell))=s.units c (R.read c z.val) :=
    eventMass_eq s c cell L sel marked
  refine ⟨sumAfter ▸ s.topPos next,sumOn ▸ s.live c _ z.property,fun i hi => ?_⟩
  rw [sumOn,sumAfter,←joint_eq_restrict s c cell L sel cover marked i hi]
  have joint := posterior_joint s cell c z i
  exact joint.symm.trans (Nat.mul_comm _ _)

end Edition.MarkedHardPartition

#print axioms Edition.MarkedHardPartition.top_total
#print axioms Edition.MarkedHardPartition.eventMass_eq
#print axioms Edition.MarkedHardPartition.joint_eq_restrict
#print axioms Edition.MarkedHardPartition.reached_sameLaw
