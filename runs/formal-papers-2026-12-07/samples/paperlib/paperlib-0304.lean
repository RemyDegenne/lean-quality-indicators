@[expose] public section

open Filter Metric Set

open scoped ENNReal NNReal Topology

namespace Real

section FractalDimension

theorem strictMonoOn_upperBoxDim_expTakagiGraph :
    StrictMonoOn (fun r : ℝ ↦ Metric.upperBoxDim (expTakagiGraph r)) (Ico (1 / 2) 1) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  dsimp only
  rw [upperBoxDim_expTakagiGraph_of_half_le hr₁.1 hr₁.2,
    upperBoxDim_expTakagiGraph_of_half_le hr₂.1 hr₂.2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
  have hlt_real : 2 + Real.log r₁ / Real.log 2 < 2 + Real.log r₂ / Real.log 2 := by
    gcongr
  have hpos_rhs : 0 < 2 + Real.log r₂ / Real.log 2 := by
    linarith [one_lt_two_add_log_div_log_two (hr₁.1.trans_lt h₁₂)]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hlt_real

end FractalDimension
end Real
end
