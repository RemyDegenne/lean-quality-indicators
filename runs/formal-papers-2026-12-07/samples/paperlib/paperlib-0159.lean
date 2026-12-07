@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set

open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

section MarchaudMaps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsMarchaudMap.exists_enlargement_subset_thickening [ProperSpace E] {H : E → Set E}
    (hH : IsMarchaudMap H) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, setValuedEnlargement H δ x ⊆ Metric.thickening ε (H x) := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := hH.exists_delta_subset_thickening x (half_pos hε)
  refine ⟨min (δ₁ / 2) (ε / 2), lt_min (half_pos hδ₁) (half_pos hε), ?_⟩
  rintro v ⟨y, hy, w, hw, hvw⟩
  have hy' : dist y x < δ₁ := hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
  obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp (hsub y hy' hw)
  exact Metric.mem_thickening_iff.mpr ⟨u, hu, by
    calc dist v u ≤ dist v w + dist w u := dist_triangle v w u
      _ < min (δ₁ / 2) (ε / 2) + ε / 2 := add_lt_add_of_le_of_lt hvw hwu
      _ ≤ ε / 2 + ε / 2 := add_le_add_left (min_le_right _ _) _
      _ = ε := add_halves ε⟩

end MarchaudMaps
end ODE
end
