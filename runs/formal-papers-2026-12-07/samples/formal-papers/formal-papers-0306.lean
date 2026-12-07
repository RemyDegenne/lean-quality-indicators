public section

namespace Papers.arxiv_2205_05864

open Set

@[simp]
theorem cfl2DPureDiff_iff {rx ry : ℝ} :
    CFL2DPureDiff rx ry ↔ max rx ry ≤ 1 / 2 := by rfl

end Papers.arxiv_2205_05864
end
