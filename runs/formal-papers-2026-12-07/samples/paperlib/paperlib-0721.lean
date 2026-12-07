@[expose] public section

open Metric Set Filter

open scoped Topology Pointwise

namespace StarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedBall_def [ProperSpace E] (r : ℝ) (hr : 0 < r) :
    closedBall (E := E) r hr = ⟨Metric.closedBall (0 : E) r, Convex.isStarBody_closedBall hr⟩ := rfl

end StarBody
end
