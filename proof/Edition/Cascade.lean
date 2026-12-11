import Edition.RelationalMethod
import Edition.Probability
import Edition.Entropy
import Edition.Optimization
import Edition.LogBracket

/-! Finite observational probabilities, the multiplicative entropy score and
the same first/second-stage prior. All atom totals are computed from a single
additive reading on disjoint lists. -/
namespace Edition.Cascade
universe u
open Edition.Optimization

structure EventReadout (X : Type u) where
  read : List X → Nat
  empty : read [] = 0
  disjointStep : ∀ (i : X) (rest : List X), i ∉ rest → rest.Nodup →
    read (i :: rest) = read [i] + read rest

def EventReadout.atom {X : Type u} (B : EventReadout X) (i : X) := B.read [i]

theorem reconstruct {X : Type u} (B : EventReadout X) (xs : List X) (h : xs.Nodup) :
    B.read xs = sumMass xs B.atom := by
  induction xs with
  | nil => exact B.empty
  | cons i xs ih =>
    cases h with
    | cons notEqual tail =>
      have step := B.disjointStep i xs (fun mem => notEqual i mem rfl) tail
      exact step.trans (congrArg (B.atom i + ·) (ih tail))

private theorem mass_sublist {X : Type u} (q : X → Nat) {a b : List X} (h : a.Sublist b) :
    sumMass a q ≤ sumMass b q := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons i _ ih => exact Nat.add_le_add_left ih (q i)

private theorem filtered_sublist {X : Type u} (test : X → Bool) (xs : List X) :
    (xs.filter test).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    cases h : test i with
    | false =>
      rw [List.filter_cons_of_neg (fun eq => Bool.noConfusion (h.symm.trans eq))]
      exact List.Sublist.cons i ih
    | true =>
      rw [List.filter_cons_of_pos h]
      exact List.Sublist.cons_cons i ih

theorem subevent_bounds {X : Type u} (B : EventReadout X) (all e : List X) (test : X → Bool)
    (space : all.Nodup) (sub : e.Sublist all) :
    B.read (e.filter test) ≤ B.read e ∧ B.read e ≤ B.read all := by
  have ee : e.Nodup := List.Nodup.sublist sub space
  have cut : (e.filter test).Sublist e := filtered_sublist test e
  rw [reconstruct B (e.filter test) (List.Nodup.sublist cut ee), reconstruct B e ee,
    reconstruct B all space]
  exact ⟨mass_sublist B.atom cut,mass_sublist B.atom sub⟩

/-- Current-coordinate conditional product on distinct cells for an actual
non-null conditioning subevent. The denominator of the conditional uses the same
unnormalized mass as the numerator of the event, all three ratios lie in the unit
interval, and the equations preserve the marginal normalization. -/
theorem conditional_product {X : Type u} (B : EventReadout X) (all e : List X)
    (test : X → Bool) (nodup : all.Nodup) (sub : e.Sublist all)
    (positive : 0 < B.read e) :
    let joint : Ratio := ⟨B.read (e.filter test),B.read all⟩
    let event : Ratio := ⟨B.read e,B.read all⟩
    let conditional : Ratio := ⟨B.read (e.filter test),B.read e⟩
    joint.finite ∧ event.finite ∧ conditional.finite ∧
    joint.numerator ≤ joint.denominator ∧
    event.numerator ≤ event.denominator ∧
    conditional.numerator ≤ conditional.denominator ∧
    joint.equalValue (event.times conditional) := by
  have ⟨hcut, he⟩ := subevent_bounds B all e test nodup sub
  have space : 0 < B.read all := Nat.lt_of_lt_of_le positive he
  refine ⟨space, space, positive, Nat.le_trans hcut he, he, hcut, ?_⟩
  change B.read (e.filter test)*(B.read all*B.read e) =
    (B.read e*B.read (e.filter test))*B.read all
  rw [← Edition.Arithmetic.mul_assoc,Nat.mul_comm _ (B.read e), Edition.Arithmetic.mul_assoc]

/-- Distinguish merely choosing a prior from reading it: the event and its
total determine the integer code of the cost for every candidate. The same
readout controls its finite support face. -/
theorem readout_cost {X : Type u} (B : EventReadout X) (xs : List X) (h : xs.Nodup)
    (q : X → Nat) (positive : 0 < sumMass xs q) :
    let n := sumMass xs q
    cost xs q B.atom =
      ⟨weightProduct xs q q * (B.read xs)^n, weightProduct xs q B.atom * n^n⟩ ∧
    ((cost xs q B.atom).finite ↔ ∀ i, i ∈ xs → 0 < q i → 0 < B.read [i]) := by
  exact ⟨congrArg (fun t => Ratio.mk (weightProduct xs q q * t^(sumMass xs q))
    (weightProduct xs q B.atom * (sumMass xs q)^(sumMass xs q))) (reconstruct B xs h).symm,
    cost_finite_iff xs q B.atom positive⟩

/-- The integer reading of any equal-part subdivision calibrates *this*
subevent, at the positive total obtained from its atom readout. -/
theorem calibrated_event {X : Type u} (B : EventReadout X) (xs e : List X)
    (hs : xs.Nodup) (sub : e.Sublist xs) (pos : 0 < B.read xs) (d n : Nat) (m : Nat → Nat)
    (bottom : m 0 = 0) (step : ∀ j, j < d+1 → m (j+1) = m j + m 1)
    (top : m (d+1) = B.read xs) (atEvent : m n = B.read e) (valid : n ≤ d+1) :
    0 < sumMass xs B.atom ∧ sumMass e B.atom ≤ sumMass xs B.atom ∧
    sumMass e B.atom * (d+1) = sumMass xs B.atom * n := by
  have he : e.Nodup := List.Nodup.sublist sub hs
  have hxs := reconstruct B xs hs
  have h := Probability.finiteRowProportion d m bottom step n valid
  rw [atEvent, top, hxs, reconstruct B e he] at h
  exact ⟨hxs ▸ pos, mass_sublist B.atom sub, h⟩

private theorem sum_agrees (f : Entropy.Cell → Nat) (xs : List Entropy.Cell) :
    sumMass xs f = Entropy.total f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (f a + ·) ih

/-- The exponentiated cost uses the two *same* additive coordinates for
which Entropy.chain and Gibbs equality were proved, including absent cells. -/
theorem entropy_code (xs : List Entropy.Cell) :
    let q := Entropy.weight
    let p := Entropy.referenceWeight
    let n := Entropy.total q xs
    cost xs q p =
      ⟨2^(Entropy.score true xs) * (Entropy.total p xs)^n,
       2^(Entropy.score false xs) * n^n⟩ := by
  have qpow := weighted_power_network xs Entropy.weight Entropy.weight
    (Entropy.bits true) 2 (fun c _ hc => by cases c with
      | live a b => rfl
      | absent a => exact (Nat.lt_irrefl _ hc).elim)
  have ppow := weighted_power_network xs Entropy.weight Entropy.referenceWeight
    (Entropy.bits false) 2 (fun c _ hc => by cases c with
      | live a b => rfl
      | absent a => exact (Nat.lt_irrefl _ hc).elim)
  change Ratio.mk _ _ = _
  rw [qpow, ppow, sum_agrees, sum_agrees]
  dsimp only [weightedSum]
  rw [sum_agrees, sum_agrees]
  rfl

/-- Counting-prior completion followed by revision, with the same atom
reading as first-stage answer and second-stage prior. This is an identity
of the entire feasible-path relation, for arbitrary predicates on finite
rational histograms. It asserts no optimizer exists. -/
theorem counting_then_revision {X : Type u} (B : EventReadout X) (xs : List X)
    (initial retained fresh : (X → Nat) → Prop) (q : X → Nat)
    (valid : ∀ x, initial x → 0 < sumMass xs x) (atoms : 0 < xs.length) :
    NormalizedPath xs (cost xs) (fun _ : Unit => True) (fun _ _ => 1)
        initial retained fresh () B.atom q ↔
      NormalizedMax xs initial B.atom ∧
        NormalizedOpt xs B.atom (fun x => retained x ∧ fresh x) q := by
  have first := normalized_counting_opt_iff xs initial B.atom valid atoms
  exact ⟨fun ⟨_,h₁,h₂⟩ => ⟨first.mp h₁,h₂⟩,
    fun ⟨h₁,h₂⟩ => ⟨True.intro,first.mpr h₁,h₂⟩⟩

/-- Normalized singleton observations determine the common mid-stage law.
The denominators come from the measured whole events, by reconstruction. -/
theorem path_from_same_observations {X R : Type u} (B C : EventReadout X)
    (xs : List X) (nodup : xs.Nodup) (posB : 0 < B.read xs) (posC : 0 < C.read xs)
    (observed : ∀ i, i ∈ xs → C.read xs * B.read [i] = B.read xs * C.read [i])
    (allowed : R → Prop) (refs : R → X → Nat) (initial retained fresh : (X → Nat) → Prop)
    (ground : initial B.atom ↔ initial C.atom) (label : R) (q : X → Nat) :
    NormalizedPath xs (cost xs) allowed refs initial retained fresh label B.atom q ↔
      NormalizedPath xs (cost xs) allowed refs initial retained fresh label C.atom q := by
  apply normalized_path_same_mid xs allowed refs initial retained fresh label B.atom C.atom q _ ground
  have hB := reconstruct B xs nodup
  have hC := reconstruct C xs nodup
  exact ⟨hB ▸ posB,hC ▸ posC,fun i hi => by
    rw [← hB,← hC]
    exact observed i hi⟩

/-- The release's relational report seed now operates on all the counting
optima. Distinct maximizing candidates survive even when their reports agree. -/
theorem complete_counting_report {X H O : Type u} (xs : List X) (candidate : H → X → Nat)
    (C : (X → Nat) → Prop) (report : H → O) (s : Setoid O) (o : O)
    (valid : ∀ q, C q → 0 < sumMass xs q) (atoms : 0 < xs.length) :
    Foundation.RelationalMethod.answer (fun h => NormalizedOpt xs (fun _ => 1) C (candidate h))
      report s o ↔ ∃ h, NormalizedMax xs C (candidate h) ∧ s.r (report h) o := by
  constructor
  · rintro ⟨h,hq,he⟩
    exact ⟨h,(normalized_counting_opt_iff xs C _ valid atoms).mp hq,he⟩
  · rintro ⟨h,hq,he⟩
    exact ⟨h,(normalized_counting_opt_iff xs C _ valid atoms).mpr hq,he⟩

end Edition.Cascade
#print axioms Edition.Cascade.reconstruct
#print axioms Edition.Cascade.subevent_bounds
#print axioms Edition.Cascade.conditional_product
#print axioms Edition.Cascade.readout_cost
#print axioms Edition.Cascade.calibrated_event
#print axioms Edition.Cascade.entropy_code

#print axioms Edition.Cascade.complete_counting_report
#print axioms Edition.Cascade.counting_then_revision
#print axioms Edition.Cascade.path_from_same_observations
