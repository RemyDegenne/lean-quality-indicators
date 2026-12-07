public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2608_00482

theorem adaGradPrecond_eq_sqrt_inv {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond variant f δ η x₀ k =
      CFC.sqrt (adaGradAccumulator variant f δ η x₀ k)⁻¹ := by
  rw [adaGradPrecond_eq]
  exact (posSemidef_adaGradAccumulator variant f δ η x₀ k).inv_sqrt

end Papers.arxiv_2608_00482
end
end
