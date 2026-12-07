public section

namespace Papers.arxiv_2504_10233

open Finset

open scoped ENNReal NNReal

theorem nat_land_two_pow_eq_ite_ne_zero (w k : ℕ) :
    w &&& 2 ^ k = if w &&& 2 ^ k ≠ 0 then 2 ^ k else 0 := by
  rw [nat_land_two_pow]
  by_cases h : w.testBit k
  · simp [h]
  · simp [h]

end Papers.arxiv_2504_10233
end
