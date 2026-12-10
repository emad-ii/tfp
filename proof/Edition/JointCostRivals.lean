import Edition.ProjectedPosterior
set_option genInjectivity false

namespace Edition.JointCostRivals
open Optimization HardEvidenceProjection LogOrder
open FiniteBayes (Law Kernel push posterior)
open ProjectedPosterior (signal)
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq Y]

structure Experiment (X : Type u) (Y : Type v) where
  prior : Law X Nat
  channel : Kernel X Y Nat
  observed : Y
  reached : 0 < (push prior channel).mass observed

private def cells (e : Experiment X Y) := RationalChain.grid e.prior.support e.channel.support
private def refLaw (e : Experiment X Y) := RationalChain.joint e.prior.mass e.channel.weight
private def restricted (e : Experiment X Y) := restrict (signal e.observed) (refLaw e)

private theorem sum_eq_total {S : Type u} (xs : List S) (f : S → Nat) :
    sumMass xs f = FiniteBayes.total xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (f a + ·) ih

omit [DecidableEq Y] in
private theorem joint_scale (e : Experiment X Y) :
    sumMass (cells e) (refLaw e) = (push e.prior e.channel).scale := by
  change sumMass (RationalChain.grid _ _) (RationalChain.joint _ _) = e.prior.scale * e.channel.scale
  rw [RationalChain.joint_total _ _ _ _ e.channel.scale
      (fun a _ => (sum_eq_total _ _).trans (e.channel.normalized a)),
    sum_eq_total, e.prior.normalized]

private theorem normalizer (e : Experiment X Y) :
    RealKLExtension.eventMass (cells e) (signal e.observed) (refLaw e) =
      (push e.prior e.channel).mass e.observed :=
  ProjectedPosterior.event_marginal _ _ _

private theorem positiveEvent (e : Experiment X Y) :
    0 < RealKLExtension.eventMass (cells e) (signal e.observed) (refLaw e) :=
  (normalizer e).symm ▸ e.reached

def minimum (e : Experiment X Y) :=
  eventValue (cells e) (signal e.observed) (refLaw e) (positiveEvent e)

def Optimal (e : Experiment X Y) (q : X × Y → Nat) :=
  NormalizedOpt (cells e) (refLaw e) (Face (cells e) (signal e.observed)) q

theorem attained (e : Experiment X Y) : ∃ q, Optimal e q :=
  ⟨restricted e,conditioned_attains _ _ _ (positiveEvent e)⟩

theorem optimum_cuts (e : Experiment X Y) {q : X × Y → Nat} (opt : Optimal e q)
    (hq : 0 < sumMass (cells e) q) (hp : 0 < sumMass (cells e) (refLaw e))
    (fin : (cost (cells e) q (refLaw e)).finite) (m n : Nat) :
    lowerCut (RationalKL.finiteValue (cells e) q (refLaw e) hq hp fin) m n ↔
    lowerCut (minimum e) m n := by
  have face := opt.1
  have same := (optimizer_iff _ _ _ _ (positiveEvent e)).mp opt
  exact ⟨(hits_minimum_iff _ _ _ _ face hp (positiveEvent e) fin).mpr same m n,
          event_lower _ _ _ _ face hp (positiveEvent e) fin m n⟩

private theorem onePower (x : Nat) : x^1=x := Nat.one_mul x

private theorem minimum_le_iff (e f : Experiment X Y) :
    ReadsLE (minimum e) (minimum f) ↔
      (push f.prior f.channel).mass f.observed * (push e.prior e.channel).scale ≤
      (push e.prior e.channel).mass e.observed * (push f.prior f.channel).scale := by
  refine (bit_order_iff _ _ 1 1 Nat.zero_lt_one Nat.zero_lt_one).trans ?_
  change (sumMass (cells e) (refLaw e))^1 * (RealKLExtension.eventMass (cells f) (signal f.observed) (refLaw f))^1 ≤
    (sumMass (cells f) (refLaw f))^1 * (RealKLExtension.eventMass (cells e) (signal e.observed) (refLaw e))^1 ↔ _
  rw [onePower,onePower,onePower,onePower,joint_scale,joint_scale,normalizer,normalizer,
    Nat.mul_comm (push e.prior e.channel).scale, Nat.mul_comm (push f.prior f.channel).scale]

/-- The omitted predictive probability is exactly what is needed for the
optimal value. All strict rational lower cuts identify it, in both directions. -/
theorem minimum_same_iff_evidence (e f : Experiment X Y) :
    (∀ m n, lowerCut (minimum e) m n ↔ lowerCut (minimum f) m n) ↔
    Channel.Ratio.Equivalent ((push e.prior e.channel).atPoint e.observed)
      ((push f.prior f.channel).atPoint f.observed) := by
  constructor
  · intro same
    exact Nat.le_antisymm ((minimum_le_iff f e).mp (fun m n => (same m n).mpr))
      ((minimum_le_iff e f).mp (fun m n => (same m n).mp))
  · intro eq m n
    exact ⟨(minimum_le_iff e f).mpr (Nat.le_of_eq eq.symm) m n,
      (minimum_le_iff f e).mpr (Nat.le_of_eq eq) m n⟩

private def uniformBool : Law Bool Nat :=
  let k := FiniteBayes.ofBinaryChannel (⟨1,1,1,1,by decide,by decide,by decide,by decide,rfl⟩ : Channel.BinaryChannel Nat)
  ⟨k.support,k.distinct,k.weight false,k.offSupport false,k.scale,k.positive,k.normalized false⟩

def frequent : Experiment Bool Bool :=
  ⟨uniformBool, FiniteBayes.ofBinaryChannel
    (⟨1,3,3,1,by decide,by decide,by decide,by decide,rfl⟩ : Channel.BinaryChannel Nat),true,by decide⟩

def rare : Experiment Bool Bool :=
  ⟨uniformBool, FiniteBayes.ofBinaryChannel
    (⟨1,7,3,5,by decide,by decide,by decide,by decide,rfl⟩ : Channel.BinaryChannel Nat),true,by decide⟩

theorem same_prior : frequent.prior = rare.prior := rfl

theorem same_posterior (x : Bool) :
    Channel.Ratio.Equivalent ((posterior frequent.prior frequent.channel true frequent.reached).atPoint x)
      ((posterior rare.prior rare.channel true rare.reached).atPoint x) := by cases x <;> rfl

/-- This specific choice of count denominators also makes the actual posterior
records identical, before identifying normalized probability rays. -/
theorem identical_posterior_record :
    posterior frequent.prior frequent.channel true frequent.reached =
      posterior rare.prior rare.channel true rare.reached := by
  change FiniteBayes.Law.mk _ _ _ _ _ _ _ = FiniteBayes.Law.mk _ _ _ _ _ _ _
  rfl

theorem informative_posterior :
    Channel.Ratio.Equivalent (frequent.prior.atPoint true) ⟨1,2,by decide⟩ ∧
    Channel.Ratio.Equivalent ((posterior frequent.prior frequent.channel true frequent.reached).atPoint true) ⟨3,4,by decide⟩ :=
  ⟨rfl,rfl⟩

theorem evidence_probabilities :
    Channel.Ratio.Equivalent ((push frequent.prior frequent.channel).atPoint true) ⟨1,2,by decide⟩ ∧
    Channel.Ratio.Equivalent ((push rare.prior rare.channel).atPoint true) ⟨1,4,by decide⟩ :=
  ⟨rfl,rfl⟩

theorem full_joint_rays_separate : ¬sameLaw (cells frequent) (refLaw frequent) (refLaw rare) := by
  intro h
  have c := h.2.2 (true,true) (List.Mem.tail _ (.tail _ (.tail _ (.head _))))
  exact (by decide : ¬(16*3=8*3)) c

theorem signal_slice_rays_agree : sameLaw (cells frequent) (restricted frequent) (restricted rare) := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩ _
  cases x <;> cases y <;> rfl

theorem shared_optimizer : Optimal frequent (restricted rare) ∧ Optimal rare (restricted rare) :=
  ⟨(optimizer_iff _ _ _ _ (positiveEvent frequent)).mpr
    ⟨by decide,by decide,fun ⟨x,y⟩ _ => by cases x <;> cases y <;> rfl⟩,
   conditioned_attains _ _ _ (positiveEvent rare)⟩

/-- Binary logarithms are compared through their actual checked integer cuts. -/
theorem distinguishing_cut :
    ¬lowerCut (minimum frequent) 3 2 ∧ lowerCut (minimum rare) 3 2 := by
  constructor
  · intro h
    have h' := (bracket_cut_iff _ 1 Nat.zero_lt_one 3 2).mp h
    exact (by decide : ¬(4^2*2^(3*1) < 8^2)) h'
  · apply (bracket_cut_iff _ 1 Nat.zero_lt_one 3 2).mpr
    exact (by decide : 4^2*2^(3*1) < 16^2)

private theorem composePow (a k n : Nat) : (a^k)^n=a^(k*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,ih,Nat.mul_succ,Optimization.power_add]

private theorem pow2strict {a b : Nat} : 2^a < 2^b ↔ a < b := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun rev => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) rev) h)
  · intro h
    induction h with
    | refl =>
      rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide : 0<2))
    | step _ ih =>
      exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-- Every rational comparison of the minimum, when the signal probability
is an exact inverse power of two. No logarithm evaluator enters the proof. -/
theorem dyadic_minimum (e : Experiment X Y) (k : Nat)
    (mark : (push e.prior e.channel).scale = (push e.prior e.channel).mass e.observed * 2^k)
    (m n : Nat) : lowerCut (minimum e) m n ↔ m < k*n := by
  refine (bracket_cut_iff _ 1 Nat.zero_lt_one m n).trans ?_
  change (RealKLExtension.eventMass (cells e) (signal e.observed) (refLaw e))^n * 2^(m*1) <
    (sumMass (cells e) (refLaw e))^n ↔ _
  rw [normalizer,joint_scale,mark,Optimization.product_power,composePow,Nat.mul_one]
  apply Iff.trans _ pow2strict
  exact ⟨fun h => Nat.lt_of_not_ge (fun rev => Nat.not_lt_of_ge (Nat.mul_le_mul_left _ rev) h),
    fun h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos e.reached)⟩

theorem exact_bit_costs (m n : Nat) :
    (lowerCut (minimum frequent) m n ↔ m<n) ∧
    (lowerCut (minimum rare) m n ↔ m<2*n) := by
  have h := dyadic_minimum frequent 1 rfl m n
  rw [Nat.one_mul] at h
  exact ⟨h,dyadic_minimum rare 2 rfl m n⟩


theorem marked_joint_cell :
    Channel.Ratio.Below (FiniteBayes.jointPoint rare.prior rare.channel true true)
      (FiniteBayes.jointPoint frequent.prior frequent.channel true true) :=
  (by decide : 3*8 < 3*16)

/-- Even a single rational decision about the optimal joint divergence has
no factor through the pair of actual pre- and post-observation law records. -/
theorem no_prior_posterior_decision :
    ¬ ∃ test : Law Bool Nat → Law Bool Nat → Prop, ∀ e : Experiment Bool Bool,
      test e.prior (posterior e.prior e.channel e.observed e.reached) ↔
        lowerCut (minimum e) 3 2 := by
  rintro ⟨test,spec⟩
  have yes := (spec rare).mpr distinguishing_cut.2
  exact distinguishing_cut.1 ((spec frequent).mp yes)


end Edition.JointCostRivals

#print axioms Edition.JointCostRivals.Experiment
#print axioms Edition.JointCostRivals.minimum
#print axioms Edition.JointCostRivals.Optimal
#print axioms Edition.JointCostRivals.attained
#print axioms Edition.JointCostRivals.optimum_cuts
#print axioms Edition.JointCostRivals.minimum_same_iff_evidence
#print axioms Edition.JointCostRivals.frequent
#print axioms Edition.JointCostRivals.rare
#print axioms Edition.JointCostRivals.same_prior
#print axioms Edition.JointCostRivals.same_posterior
#print axioms Edition.JointCostRivals.identical_posterior_record
#print axioms Edition.JointCostRivals.informative_posterior
#print axioms Edition.JointCostRivals.evidence_probabilities
#print axioms Edition.JointCostRivals.full_joint_rays_separate
#print axioms Edition.JointCostRivals.signal_slice_rays_agree
#print axioms Edition.JointCostRivals.shared_optimizer
#print axioms Edition.JointCostRivals.distinguishing_cut
#print axioms Edition.JointCostRivals.dyadic_minimum
#print axioms Edition.JointCostRivals.exact_bit_costs
#print axioms Edition.JointCostRivals.marked_joint_cell
#print axioms Edition.JointCostRivals.no_prior_posterior_decision

