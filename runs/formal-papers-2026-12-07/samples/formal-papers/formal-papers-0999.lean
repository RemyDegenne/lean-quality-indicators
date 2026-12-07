public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Asymptotics

open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

section SmallRAsymptotics

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

@[simp]
theorem uncondMFPTResetCurve_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (r : ℝ) :
    uncondMFPTResetCurve P₀ T₀ r =
      if 0 < r then uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀)
      else uncondMFPT P₀ T₀ := by
  rw [uncondMFPTResetCurve]

end SmallRAsymptotics
end Papers.arxiv_2502_09127
end
end
