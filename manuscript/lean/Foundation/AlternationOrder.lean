import Foundation.Alternation

/-! Starting either of two supported affine KL projection sequences determines the same limit. -/

namespace Foundation.Information
open Filter
open scoped Topology

variable {ι J K : Type*} [Fintype ι] {f : J → ι → ℝ} {g : K → ι → ℝ} {b : J → ℝ} {c : K → ℝ}
  {p a : ι → ℝ}

theorem alternating_moment_projections_either_order (hp : IsLaw p) (hpos : ∀ i, 0 < p i)
    (ha : a ∈ momentFamily f b ∩ momentFamily g c) (hapos : ∀ i, 0 < a i) :
    Nonempty (AlternatingRun (momentFamily f b) (momentFamily g c) p) ∧
    Nonempty (AlternatingRun (momentFamily g c) (momentFamily f b) p) ∧
    ∃! r, r ∈ minimizers (fun q => updateCost q p) (momentFamily f b ∩ momentFamily g c) ∧
      (∀ s : AlternatingRun (momentFamily f b) (momentFamily g c) p,
        Tendsto s.x atTop (𝓝 r) ∧ Tendsto s.y atTop (𝓝 r)) ∧
      (∀ s : AlternatingRun (momentFamily g c) (momentFamily f b) p,
        Tendsto s.x atTop (𝓝 r) ∧ Tendsto s.y atTop (𝓝 r)) := by
  have ha' : a ∈ momentFamily g c ∩ momentFamily f b := ⟨ha.2, ha.1⟩
  obtain ⟨existsAB, r, ⟨hr, limitsAB⟩, only⟩ := alternating_moment_projections hp hpos ha hapos
  obtain ⟨existsBA, s, ⟨hs, limitsBA⟩, _⟩ := alternating_moment_projections hp hpos ha' hapos
  have hs' : s ∈ minimizers (fun q => updateCost q p) (momentFamily f b ∩ momentFamily g c) := by
    simpa only [Set.inter_comm (momentFamily g c) (momentFamily f b)] using hs
  have hsr : s = r := only s ⟨hs', fun run => by
    have hlim := run.tends_to_projection hp hpos ha hapos hs'
    obtain ⟨hx, hy⟩ := (Prod.tendsto_iff _ _).mp hlim
    exact ⟨(tendsto_add_atTop_iff_nat 1).mp hx, hy⟩⟩
  subst s
  exact ⟨existsAB, existsBA, r, ⟨hr, limitsAB, limitsBA⟩, fun q hq => only q ⟨hq.1, hq.2.1⟩⟩

end Foundation.Information
