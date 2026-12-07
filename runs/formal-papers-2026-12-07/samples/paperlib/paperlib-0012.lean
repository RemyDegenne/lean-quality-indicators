public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ContDiff ENNReal NNReal

namespace MeasureTheory.Measure

section OptimalConstant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem logSobolevConstant_def (μ : Measure E) :
    logSobolevConstant μ = ⨅ C : {C : ℝ≥0 // LogSobolevInequality μ C}, (C.1 : ℝ≥0∞) := (rfl)

end OptimalConstant
end MeasureTheory.Measure
end
end
