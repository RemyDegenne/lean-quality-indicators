@[expose] public section

open Filter Metric Set

open scoped NNReal

namespace LipschitzFree

section Witnesses

theorem norm_delta_one_real : ‖delta (1 : ℝ)‖ = 1 := by
  rw [norm_delta, dist_zero_right, Real.norm_eq_abs, abs_one]

end Witnesses
end LipschitzFree
end
