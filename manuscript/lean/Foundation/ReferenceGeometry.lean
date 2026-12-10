import Foundation.InformationGeometry

noncomputable section
open scoped BigOperators

namespace Foundation.Information

variable {ι : Type*} [Fintype ι]

def amplitudeDot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

/-- Reflection in the perpendicular hyperplane for a unit normal. -/
def reflectUnit (a x : ι → ℝ) (i : ι) : ℝ :=
  x i - 2 * amplitudeDot a x * a i

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

def splitAmplitude (w : ∀ i, κ i → ℝ) (x : ι → ℝ) (j : Sigma κ) : ℝ :=
  Real.sqrt (w j.1 j.2) * x j.1

theorem splitAmplitude_dot (w : ∀ i, κ i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (h₁ : ∀ i, ∑ j, w i j = 1) (x y : ι → ℝ) :
    amplitudeDot (splitAmplitude w x) (splitAmplitude w y) = amplitudeDot x y := by
  unfold amplitudeDot
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : κ i) :
      splitAmplitude w x ⟨i,j⟩ * splitAmplitude w y ⟨i,j⟩ =
        w i j * (x i * y i) := by
    unfold splitAmplitude
    change Real.sqrt (w i j) * x i * (Real.sqrt (w i j) * y i) = _
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i j)]
  simp_rw [h]
  rw [← Finset.sum_mul, h₁ i, one_mul]

omit [Fintype ι] [∀ i, Fintype (κ i)] in
theorem splitAmplitude_reference (w : ∀ i, κ i → ℝ) (b : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    splitAmplitude w (rootLaw b) = rootLaw (fun j : Sigma κ => w j.1 j.2 * b j.1) := by
  funext j
  simp only [splitAmplitude, rootLaw, Real.sqrt_mul (hw j.1 j.2)]
  ring

theorem splitAmplitude_reflection (w : ∀ i, κ i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (h₁ : ∀ i, ∑ j, w i j = 1) (a x : ι → ℝ) :
    splitAmplitude w (reflectUnit a x) =
      reflectUnit (splitAmplitude w a) (splitAmplitude w x) := by
  funext j
  simp only [reflectUnit, splitAmplitude_dot w hw h₁, splitAmplitude]
  ring

/-- A vector with unequal coordinates cannot be sent to its negative by
reflection perpendicular to the all-ones normal. -/
theorem countingReflect_ne_neg_of_unequal (x : ι → ℝ) {i j : ι} (h : x i ≠ x j) :
    countingReflect x ≠ -x := by
  intro he
  have hi := congrFun he i
  have hj := congrFun he j
  change x i - 2 * (∑ k, x k) / (Fintype.card ι : ℝ) = -x i at hi
  change x j - 2 * (∑ k, x k) / (Fintype.card ι : ℝ) = -x j at hj
  apply h
  linarith

/-- Exact 1+2 split of the two-atom uniform unit amplitude, expressed as a
three-coordinate vector. Rechoosing the three-atom counting normal fails. -/
theorem unequal_counting_split_fails :
    let a : Fin 3 → ℝ := fun i => if i = 0 then Real.sqrt 2 / 2 else 1/2
    countingReflect a ≠ -a := by
  dsimp
  apply countingReflect_ne_neg_of_unequal _ (i := 0) (j := 1)
  norm_num

#print axioms countingReflect_ne_neg_of_unequal
#print axioms unequal_counting_split_fails
#print axioms splitAmplitude_dot
#print axioms splitAmplitude_reference
#print axioms splitAmplitude_reflection

end Foundation.Information
