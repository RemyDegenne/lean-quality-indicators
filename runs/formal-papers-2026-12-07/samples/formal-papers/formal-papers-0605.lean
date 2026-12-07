public section

noncomputable section

namespace Papers.arxiv_2408_00285

open Bundle Filter Flow Function MeasureTheory Metric Set Topology TopologicalSpace

open scoped Bundle ContDiff ENNReal Manifold

section ScalarMultipliedVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]

theorem exists_dense_orbit_toFlow_smul_of_pos_on_compl (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (hα : ∀ x ∉ (toFlow X hr).stationarySet, 0 < α x ∧ α x ≤ 1)
    (hdense : ∃ x : M, Dense ((toFlow X hr).orbit x)) :
    ∃ x : M, Dense ((toFlow (α • X) hr).orbit x) := by
  obtain ⟨x, hx⟩ := hdense
  exact ⟨x, (orbit_toFlow_smul_eq_of_pos_on_compl α X hr hα x).symm ▸ hx⟩

end ScalarMultipliedVectorField
end Papers.arxiv_2408_00285
end
end
