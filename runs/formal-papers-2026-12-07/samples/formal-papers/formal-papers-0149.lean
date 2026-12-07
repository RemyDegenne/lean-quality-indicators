public section

open scoped Finset

namespace Papers.arxiv_2407_16588

section MissingEdgesAndDefectiveCliques

variable {V : Type*} [DecidableEq V]

@[simp]
theorem residualGap_empty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    residualGap G k ∅ = (k : ℤ) := by
  simp [residualGap]

end MissingEdgesAndDefectiveCliques
end Papers.arxiv_2407_16588
end
