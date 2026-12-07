public section

open Set Real Complex Filter

open scoped Topology FourierTransform

namespace MeasureTheory

section EulerHomogOpDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eulerHomogOp_def (f : ℝ → E) :
    eulerHomogOp f = fun t ↦ t • deriv f t := by rfl

end EulerHomogOpDefs
end MeasureTheory
end
