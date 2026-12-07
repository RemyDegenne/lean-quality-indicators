@[expose] public section

namespace Papers.arxiv_2507_20428

open scoped Nat

@[simp]
theorem log2Remainder_one : log2Remainder 1 = Real.log 2 := by
  rw [log2Remainder_def, log2PartialSum_one, sub_zero]

end Papers.arxiv_2507_20428
end
