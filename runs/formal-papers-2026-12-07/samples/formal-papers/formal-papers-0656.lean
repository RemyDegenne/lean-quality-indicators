public section

open Complex ContinuousLinearMap Filter Topology

open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2301_08655

section ShiftAndLabel

@[simp]
theorem shiftV_apply (ψ : L2Z) (n : ℤ) : shiftV ψ n = ψ (n - 1) := by
  simp [shiftV]

end ShiftAndLabel
end Papers.arxiv_2301_08655
end
