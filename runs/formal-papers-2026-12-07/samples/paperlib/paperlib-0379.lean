public section

open Filter Function Metric MeasureTheory Set

open scoped RealInnerProductSpace Topology intervalIntegral ContDiff

namespace ODE

section Chart

section NormedFactor

variable {E : Type*} [NormedAddCommGroup E]

theorem poincareFactor_def : poincareFactor (E := E) = fun x ↦ √(1 + ‖x‖ ^ 2) := (rfl)

end NormedFactor
end Chart
end ODE
end
