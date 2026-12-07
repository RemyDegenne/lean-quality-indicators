public section

namespace Papers.arxiv_2504_00301

open Filter Function MeasureTheory Set Topology

theorem stationaryInv_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    stationaryInv w hN = trajInv (stationaryTraj w hN) := by rfl

end Papers.arxiv_2504_00301
end
