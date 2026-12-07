public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter intervalIntegral

section L2NormsAndBounds

theorem weightedL2Sq01_le_exp_mul_l2Sq01_of_continuousOn {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) : weightedL2Sq01 c w ≤ Real.exp c * l2Sq01 w :=
  weightedL2Sq01_le_exp_mul_l2Sq01 hc ((hw.pow 2).intervalIntegrable_of_Icc zero_le_one)

end L2NormsAndBounds
end Papers.arxiv_2401_07862
end
