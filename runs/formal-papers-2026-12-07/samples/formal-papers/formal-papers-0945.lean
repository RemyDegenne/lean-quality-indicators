public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal

open MeasureTheory Set

section SleeperStrategies

@[simp, grind =] theorem sleeperMarginal_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2) :
    sleeperMarginal pA hpA a = ∫⁻ x, pA x a ∂(sourceMeasure 2) := by rfl

end SleeperStrategies
end Papers.arxiv_2202_04103
end
end
