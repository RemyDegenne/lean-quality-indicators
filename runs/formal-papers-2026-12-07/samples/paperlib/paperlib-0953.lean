@[expose] public section

open Filter MeasureTheory Set

open scoped Topology

namespace Real

@[simp, grind =]
theorem arctanTaylorSum_zero_arg (N : ℕ) : arctanTaylorSum N 0 = 0 := by
  simp [arctanTaylorSum_def]

end Real
end
