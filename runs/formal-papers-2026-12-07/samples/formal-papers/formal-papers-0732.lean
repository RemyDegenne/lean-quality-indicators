@[expose] public section

namespace Papers.arxiv_2210_12434

open Bornology Metric Set

open scoped NNReal Pointwise

theorem one_lt_cubicThreshold {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    1 < cubicThreshold L ε := by
  have h := (threshold_gt_one_and_eq (a := 2) (div_pos hL hε)).1
  have h2 : 2 * (L / ε) = 2 * L / ε := by ring
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h2, h4] at h; rw [cubicThreshold_def]; linarith

end Papers.arxiv_2210_12434
end
