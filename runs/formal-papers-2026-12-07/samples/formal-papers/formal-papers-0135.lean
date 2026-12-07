public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace

open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

@[simp, grind =] theorem mem_orthantBall_iff {n : ℕ} {R : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ orthantBall n R ↔ ‖x‖ < R ∧ ∀ i : Fin n, 0 < x i := by
  simp [orthantBall, Metric.mem_ball, dist_zero_right]

end Papers.arxiv_2108_04522
end
end
