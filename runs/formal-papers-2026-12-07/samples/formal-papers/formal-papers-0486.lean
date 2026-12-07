public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric

open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

theorem norm_projControl_le {n : ℕ} (U : OrthogonalGroup (2 * n)) (x : Euc (2 * n)) :
    ‖projControl U x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_projControl_add_projAction U x]
  linarith [sq_nonneg ‖projAction U x‖]

end Papers.arxiv_2410_17958
end
