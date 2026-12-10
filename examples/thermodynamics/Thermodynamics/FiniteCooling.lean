import Thermodynamics.Determination

/-! An operational consequence for finite schedules. The criterion does
not postulate a bath, a cooling rate, or stationarity. -/
open scoped BigOperators
namespace Sphere.Thermodynamics
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

def runChannels (p : ι → ℝ) (ks : List (ι → ι → ℝ)) : ι → ℝ :=
  ks.foldl (fun q K => channel K q) p

theorem finite_support_invariant (p : ι → ℝ) (ks : List (ι → ι → ℝ))
    (hp : ∀ i, 0 < p i) (pn : ∑ i, p i = 1)
    (hs : ∀ K ∈ ks, (∀ i j, 0 ≤ K i j) ∧
        (∀ i, ∑ j, K i j = 1) ∧ (∀ j, ∃ i, 0 < K i j)) :
    ∀ j, 0 < runChannels p ks j := by
  induction ks generalizing p with
  | nil => exact hp
  | cons K rest ih =>
    obtain ⟨hK,hr,hcol⟩ := hs K (List.mem_cons_self ..)
    have hpos := (keeps_support_iff K hK).mpr hcol p hp pn
    have hnorm := (channel_probability K p hK (fun i => (hp i).le) hr pn).2
    exact ih (channel K p) hpos hnorm (fun Q hQ => hs Q (List.mem_cons_of_mem _ hQ))

theorem proper_ground_face_unattainable (p μ E : ι → ℝ) (m : ℝ)
    (ks : List (ι → ι → ℝ)) (hp : ∀ i, 0 < p i) (pn : ∑ i, p i = 1)
    (excited : ∃ i, E i ≠ m)
    (hs : ∀ K ∈ ks, (∀ i j, 0 ≤ K i j) ∧
        (∀ i, ∑ j, K i j = 1) ∧ (∀ j, ∃ i, 0 < K i j)) :
    runChannels p ks ≠ GroundLimit.groundLaw μ E m := by
  obtain ⟨j,hj⟩ := excited
  intro he
  have hpos := finite_support_invariant p ks hp pn hs j
  rw [he] at hpos
  simp [GroundLimit.groundLaw, GroundLimit.groundWeight, hj] at hpos

#print axioms finite_support_invariant
#print axioms proper_ground_face_unattainable
end
end Sphere.Thermodynamics
