public section

namespace Papers.arxiv_2602_05124

open Filter MeasureTheory Set

open scoped ENNReal Topology

section UniformHypercube

theorem hypercube_def (d : ℕ) (α : ℝ) :
    hypercube d α = {y : EuclideanSpace ℝ (Fin d) | ∀ c : Fin d, -α ≤ y c ∧ y c ≤ α} := by
  unfold hypercube; rfl

end UniformHypercube
end Papers.arxiv_2602_05124
end
