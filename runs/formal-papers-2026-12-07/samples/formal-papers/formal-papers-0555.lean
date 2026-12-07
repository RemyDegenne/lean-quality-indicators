public section

open Finset SimpleGraph Filter Topology

namespace Papers.arxiv_2412_11234

section Theorem2Counterexample

theorem kBip_maxDegree {Δ : ℕ} (hΔ : 0 < Δ) : (kBip Δ).maxDegree = Δ := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [kBip_degree Δ v]
  · let v₀ : Fin (2 * Δ) := ⟨0, by omega⟩
    have h := (kBip Δ).degree_le_maxDegree v₀
    rwa [kBip_degree Δ v₀] at h

end Theorem2Counterexample
end Papers.arxiv_2412_11234
end
