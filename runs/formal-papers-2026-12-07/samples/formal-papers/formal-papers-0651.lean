public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section PivotStructure

variable {K : Type*} [Field K]

@[simp] lemma mem_rightPivotSet_iff {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K)
    (j : Fin (d + 1)) : j ∈ rightPivotSet V ↔ IsRightPivot V j := by
  unfold rightPivotSet; simp [@Finset.mem_filter _ _ (Classical.decPred _)]

end PivotStructure
end
end Papers.arxiv_2402_06610
end
