public section

open Filter Function IsManifold MeasureTheory Measure Metric Set Topology TauCeti

open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.Geometry.Complex.Analytic

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem isMComplexAnalyticSet_model_iff {s : Set E} :
    IsMComplexAnalyticSet E s ↔ IsComplexAnalyticSet s := by
  simp [IsMComplexAnalyticSet, isComplexAnalyticSet_iff]

end Manifold
end PaperLib.Geometry.Complex.Analytic
end
