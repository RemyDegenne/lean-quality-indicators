public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology NNReal

namespace Papers.arxiv_1302_4618

section GaussianIntensity

theorem continuous_gaussianIntensityPdf {N : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin N)) :
    Continuous (gaussianIntensityPdf σ μ) := by
  rw [show gaussianIntensityPdf σ μ = fun y ↦ (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) *
      Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) from funext (gaussianIntensityPdf_def σ μ)]
  fun_prop

end GaussianIntensity
end Papers.arxiv_1302_4618
end
end
