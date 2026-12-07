public section

namespace Papers.arxiv_2603_12713

open Filter Matrix Metric Set Topology

open scoped NNReal

section ReflectionAndHill

section HillFeedbackHelpers

variable (c : HillCoeffs) [hc : IsAdmissibleHill c]

theorem contDiffOn_Ioi_toFeedback_p₂ : ContDiffOn ℝ 1 c.toFeedback.p₂ (Ioi 0) := by
  rw [HillCoeffs.toFeedback_p₂]; exact (contDiffOn_Ioi_hillMap hc.k₂_pos.le).of_le le_top

end HillFeedbackHelpers
end ReflectionAndHill
end Papers.arxiv_2603_12713
end
