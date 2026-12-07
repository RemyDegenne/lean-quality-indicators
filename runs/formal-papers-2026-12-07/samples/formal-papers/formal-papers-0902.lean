@[expose] public section

open Finset Colex

open scoped FinsetFamily

namespace Papers.arxiv_2106_15668

@[simp]
theorem colexGraph_zero (n : ℕ) : colexGraph n 0 = ⊥ := by ext u v; simp

end Papers.arxiv_2106_15668
end
