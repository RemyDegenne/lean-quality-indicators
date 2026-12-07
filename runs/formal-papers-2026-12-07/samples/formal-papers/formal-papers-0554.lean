public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

open scoped MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2010_09656

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]

section ProbabilisticTrace

variable [DecidableEq ι]

theorem semiBayesianBootstrapAugFac_def (D_boot : Measure Ω) (Ahat_boot : Ω → Matrix ι ι ℝ)
    (A₀ R B : Matrix ι ι ℝ) (Q₁ Q₂ : Measure (EuclideanSpace ℝ ι)) :
    semiBayesianBootstrapAugFac D_boot Ahat_boot A₀ R B Q₁ Q₂ =
      ((∫ ω, ∫ q : EuclideanSpace ℝ ι, quadForm (R * B) ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) -
        ∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ⬝ᵥ (R * B) *ᵥ (A₀⁻¹ *ᵥ q.ofLp) ∂Q₁ ∂D_boot) /
      ∫ ω, ∫ q : EuclideanSpace ℝ ι,
        quadForm (R * (R * B)) ((Ahat_boot ω)⁻¹ *ᵥ q.ofLp) ∂Q₂ ∂D_boot := rfl

end ProbabilisticTrace
end Papers.arxiv_2010_09656
end
end
