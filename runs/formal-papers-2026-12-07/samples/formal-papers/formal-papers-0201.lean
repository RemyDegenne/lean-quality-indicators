@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostPrefix

open CostModel PrefixExtraction

open scoped BigOperators

theorem advanceW_value {N : ℕ} (A : Mat N) (d : ℕ) (entry : Vec N × ℕ) :
    entryDenote (advanceW A d entry).value =
      (Matrix.mulVec (matDenote A) (entryDenote entry).1, (entryDenote entry).2 * d) := by
  rw [entryDenote_def, entryDenote_def, advanceW_def]
  dsimp only
  rw [mulVecW_value, natMul_value]

end CostPrefix
end Papers.arxiv_2609_30817
end
