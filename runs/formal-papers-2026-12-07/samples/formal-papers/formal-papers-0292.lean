public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective

open scoped Topology Pointwise InnerProductSpace BigOperators

theorem FuzzyInterval.le_right_of_mem (u : FuzzyInterval) {α x : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ u.alphaCut α) : x ≤ u.right α := by
  rw [FuzzyInterval.right_def, FuzzyInterval.alphaCut_def] at *
  exact le_csSup (u.isCompact_alphaCut α hα).bddAbove hx

end Papers.arxiv_2603_00125
end
