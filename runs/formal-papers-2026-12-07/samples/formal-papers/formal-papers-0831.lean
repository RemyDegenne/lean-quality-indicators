public section

namespace Papers.arxiv_2203_11696

@[simp] theorem driftFirstOrderMu_two (A B : ℝ) :
    driftFirstOrderMu A B 2 =
      -(A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3) := by
  rw [driftFirstOrderMu.eq_def]

end Papers.arxiv_2203_11696
end
