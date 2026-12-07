public section

noncomputable section

open Filter MeasureTheory Set Topology

open scoped ContDiff

namespace Papers.arxiv_2309_00204

theorem quadPhi_twProfile {a b : ℝ} (hab : a < b) (k z : ℝ) :
    quadPhi a b (twProfile a b k z) = quadPhi a b 0 * Real.exp (k * z) :=
  quadPhi_shockBranchInv hab

end Papers.arxiv_2309_00204
end
end
