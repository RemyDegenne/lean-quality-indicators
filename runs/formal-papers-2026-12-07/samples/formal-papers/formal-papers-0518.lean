public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace

open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

section UnitBallNeumann

theorem unitBallNeumann3D_regularConst_def (y : EuclideanSpace ℝ (Fin 3)) :
    unitBallNeumann3D_regularConst y =
      (4 * Real.pi)⁻¹ * ((1 - ‖y‖ ^ 2)⁻¹ - Real.log (2 * (1 - ‖y‖ ^ 2))) := by rfl

end UnitBallNeumann
end Papers.arxiv_1511_01662
end
end
