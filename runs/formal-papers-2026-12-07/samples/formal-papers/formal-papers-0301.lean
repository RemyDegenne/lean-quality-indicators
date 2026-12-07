public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

section SmoothReductions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem IsGoldsteinStationary.isApproxGoldsteinStationary
    {F : E → ℝ} {δ ε : ℝ} {x : E}
    (hF : Differentiable ℝ F) (h : IsGoldsteinStationary F δ ε x) :
    NonsmoothOptimization.IsApproxGoldsteinStationary F δ ε x := by
  rw [isGoldsteinStationary_def] at h
  rcases h with ⟨P, hP, _, hgInt, _, haeBall, hgradNorm⟩
  rw [NonsmoothOptimization.isApproxGoldsteinStationary_iff]
  refine ⟨∫ y : E, gradient F y ∂P, ?_, hgradNorm⟩
  have hconv : Convex ℝ (NonsmoothOptimization.goldsteinSubdiff F δ x) := by
    rw [NonsmoothOptimization.goldsteinSubdiff_def]
    exact (convex_convexHull ℝ _).closure
  have hclosed : IsClosed (NonsmoothOptimization.goldsteinSubdiff F δ x) := by
    rw [NonsmoothOptimization.goldsteinSubdiff_def]
    exact isClosed_closure
  have haeMem : ∀ᵐ y ∂P, gradient F y ∈ NonsmoothOptimization.goldsteinSubdiff F δ x := by
    filter_upwards [haeBall] with y hy
    have hyBall : y ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hy
    have hclarke : gradient F y ∈ NonsmoothOptimization.clarkeGradSet F y := by
      rw [NonsmoothOptimization.mem_clarkeGradSet_iff]
      refine VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff F y ?_
      rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
      intro η hη
      have hfd : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F y)) y :=
        (hF y).hasGradientAt.hasFDerivAt
      filter_upwards [hfd.isLittleO.bound hη] with z hz
      rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le] at hz
      rw [InnerProductSpace.toDual_apply_apply]
      linarith [hz.1]
    exact NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff F δ x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨y, hyBall, hclarke⟩)
  exact hconv.integral_mem hclosed haeMem hgInt

end SmoothReductions
end Papers.arxiv_2405_09742
end
end
