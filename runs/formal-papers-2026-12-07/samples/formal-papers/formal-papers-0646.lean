public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

theorem expect_le_sqrt_expect_sq (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) :
    P.expect f ≤ Real.sqrt (P.expect (fun h ↦ (f h) ^ 2)) := by
  refine le_trans (le_abs_self _) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_expect_le_expect_sq P f)

end Papers.arxiv_2609_40077
end
