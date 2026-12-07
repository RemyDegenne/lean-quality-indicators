@[expose] public section

namespace Papers.arxiv_2206_10279

open Filter MeasureTheory Metric Set

open scoped NNReal Topology

theorem sweeping_def (a b r : ℝ) : sweeping a b r = Set.Ioo (b - r) (a + r) := rfl

end Papers.arxiv_2206_10279
end
