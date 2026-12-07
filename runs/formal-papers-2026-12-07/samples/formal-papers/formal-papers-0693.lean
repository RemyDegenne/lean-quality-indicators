public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_05560

scoped instance instNullSingletonClassStdNormalWasserstein :
    NullSingletonClass ((stdNormalWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) :=
  nullSingletonClass_stdNormalWasserstein

scoped instance instIsProbabilityMeasureGaussianShift (s : ℕ → ℝ) :
    IsProbabilityMeasure (gaussianShiftMeasure s) := by
  rw [gaussianShiftMeasure_def]
  infer_instance

theorem stdShiftMeasure_def : stdShiftMeasure = gaussianShiftMeasure (fun _ ↦ 1) := by
  unfold stdShiftMeasure
  rfl

end Papers.arxiv_2606_05560
end
end
