@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set

open scoped NNReal Real InnerProductSpace

noncomputable section

section BivariateQuadraticDesign

theorem bivariateWeightedLoss_def {k : ℕ} (SigmaDiag δ : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin k) ℝ)
    (α : EuclideanSpace ℝ (Fin k)) :
    bivariateWeightedLoss SigmaDiag δ H α =
      (1 / 2 : ℝ) * ∑ j : Fin 2, (δ j - (Matrix.toEuclideanLin H α) j) ^ 2 / SigmaDiag j := rfl

end BivariateQuadraticDesign
end
end Papers.arxiv_2608_09218
end
