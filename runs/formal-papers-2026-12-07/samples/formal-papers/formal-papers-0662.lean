@[expose] public section

noncomputable section

open MeasureTheory Set

open scoped Real InnerProductSpace

namespace Papers.arxiv_2607_03967

section LegendrePhaseExpansion

theorem phaseExpansion_eq (fs : ℝ → ℝ) (μ₀ : ℝ) :
    fs μ₀ = (1 / (4 * π)) *
      (phaseLegendreCoeff fs 0 + 3 * phaseLegendreCoeff fs 1 * μ₀ +
        (5 / 2) * phaseLegendreCoeff fs 2 * (3 * μ₀ ^ 2 - 1)) + phaseResidual fs μ₀ := by
  rw [phaseResidual_def]
  ring

end LegendrePhaseExpansion
end Papers.arxiv_2607_03967
end
end
