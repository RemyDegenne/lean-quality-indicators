public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace

open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2301_01072

section ExponentAndAssumptions

theorem qLower_le_neg (qPos qNeg : ℝ) : qLower qPos qNeg ≤ qNeg :=
  min_le_right qPos qNeg

end ExponentAndAssumptions
end Papers.arxiv_2301_01072
end
end
