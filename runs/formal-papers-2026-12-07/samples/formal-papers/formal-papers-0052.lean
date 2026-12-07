public section

open Filter MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

theorem sqrt_two_log_ceCount_gt_six (k : ℕ) :
    6 < Real.sqrt (2 * Real.log (ceCount k : ℝ)) := by
  rw [Real.lt_sqrt (by positivity)]
  linarith [two_log_ceCount_gt_36 k]

end Papers.arxiv_2106_00542
end
