@[expose] public section

namespace Papers.arxiv_2601_00823

open Filter MeasureTheory Set Topology

section TokenCosts

@[simp]
theorem inverseTokenBudget_zero (hw : HardwareSpec) (m : TransformerSpec) :
    inverseTokenBudget hw m 0 = 0 := by
  simp [inverseTokenBudget, Real.sqrt_sq (latencyLinearCoeff_pos hw m).le]

end TokenCosts
end Papers.arxiv_2601_00823
end
