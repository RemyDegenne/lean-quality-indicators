public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology ODE

open scoped ENNReal

section ComparisonAndPositiveDefinite

@[grind =]
theorem isPositiveDefiniteOn_iff {E : Type*} [Zero E] {M : E → ℝ} {s : Set E} :
    IsPositiveDefiniteOn M s ↔ M 0 = 0 ∧ ∀ z ∈ s, z ≠ 0 → 0 < M z := by
  rfl

end ComparisonAndPositiveDefinite
end Papers.arxiv_2301_00466
end
