public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology ODE

open scoped ENNReal

section ComparisonAndPositiveDefinite

namespace IsPositiveDefinite

theorem pos_of_ne_zero {E : Type*} [Zero E] {M : E → ℝ} (hM : IsPositiveDefinite M)
    {z : E} (hne : z ≠ 0) : 0 < M z := by
  exact hM.2 z hne

end IsPositiveDefinite
end ComparisonAndPositiveDefinite
end Papers.arxiv_2301_00466
end
