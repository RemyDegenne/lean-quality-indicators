public section

noncomputable section

open Filter Function Set Topology

open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

section MeasureResolvent

theorem volterraMeasureResolvent_singleton_zero
    (μ : SignedMeasure ℝ) (T : ℝ) : volterraMeasureResolvent μ T {0} = 0 := by
  rw [← restrict_Ioc_volterraMeasureResolvent μ T,
    VectorMeasure.restrict_apply _ measurableSet_Ioc (measurableSet_singleton 0)]; simp

end MeasureResolvent
end MeasureTheory
end
end
