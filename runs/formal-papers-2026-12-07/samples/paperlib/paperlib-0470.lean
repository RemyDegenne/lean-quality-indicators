@[expose] public section

open Filter Metric NormedSpace Set Topology

open scoped NNReal

namespace Dynamics

theorem stdCuspField_def : stdCuspField = fun p : ℝ × ℝ ↦ (p.2, p.1 ^ 2) := (rfl)

end Dynamics
end
