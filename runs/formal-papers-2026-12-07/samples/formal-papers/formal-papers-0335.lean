public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

theorem mul_combExpInitCoord_zero {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℝ) * combExpInitCoord n 0 = 1 / (2 ^ n + 1 : ℝ) := by
  rw [combExpInitCoord_apply, sum_combExpDAGPaths_shortcutEdge, card_combExpDAGPaths hn]
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  field_simp [h1, h2]

end Papers.arxiv_2602_02087
end
