public section

open Set Filter Topology

namespace TopologicalGroup

section Witnesses

theorem exists_twoSidedMetric_real :
    ∃ (N : Multiplicative ℝ → ℝ) (d_L d : Multiplicative ℝ → Multiplicative ℝ → ℝ),
      (∀ x, 0 ≤ N x) ∧ N 1 = 0 ∧ (∀ x, N x⁻¹ = N x) ∧
      (∀ x y, N (x * y) ≤ N x + N y) ∧
      (∀ x y, d_L x y = N (x⁻¹ * y)) ∧
      (∀ x y, d x y = d_L x y + d_L x⁻¹ y⁻¹) ∧
      (∀ (x : Multiplicative ℝ) (S : Set (Multiplicative ℝ)),
        S ∈ 𝓝 x ↔ ∃ r > 0, ∀ y, d x y < r → y ∈ S) := by
  obtain ⟨N, d_L, d, h1, h2, h3, h4, h5, _, _, _, _, h6, _, _, _, _, h7, _⟩ :=
    exists_twoSidedMetric_of_polishGroup (Multiplicative ℝ)
  exact ⟨N, d_L, d, h1, h2, h3, h4, h5, h6, h7⟩

end Witnesses
end TopologicalGroup
end
