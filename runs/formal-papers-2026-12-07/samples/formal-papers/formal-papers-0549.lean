open Filter Set Real

open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2510_01950

public section

theorem cSelfConst_pos (x : ℝ) : 0 < cSelfConst x := by
  rw [cSelfConst_apply]
  have h1 : 0 ≤ 2 * (1 / x ^ 2 + 1 / (x - 1) ^ 2) := by positivity
  have h2 : 0 < 2 * π ^ 2 / 3 := by positivity
  linarith

end
end Papers.arxiv_2510_01950
