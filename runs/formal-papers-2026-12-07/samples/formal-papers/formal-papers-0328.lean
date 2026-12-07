public section

namespace Papers.arxiv_2610_21692

open Filter Optimization Set

open scoped Gradient Matrix RealInnerProductSpace Topology

theorem contDiff_scaledHard {d T : ℕ} (a b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hμ : 0 < μ) : ContDiff ℝ 2 (scaledHard a b μ U) := by
  rw [scaledHard_def]
  exact contDiff_const.mul ((contDiff_globalHard U hT hμ).comp (contDiff_id.const_smul b⁻¹))

end Papers.arxiv_2610_21692
end
