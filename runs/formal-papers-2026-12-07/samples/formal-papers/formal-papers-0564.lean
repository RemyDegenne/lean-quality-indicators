public section

noncomputable section

open Filter Metric Set Topology

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2109_09835

theorem dualSolRadius_def (m : ℕ) (H G ε : ℝ) :
    dualSolRadius m H G ε = (1 / (2 * (m : ℝ))) * min (ε / H) (Real.sqrt ε / G) := by rfl

end Papers.arxiv_2109_09835
end
end
