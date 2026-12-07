public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral

open scoped Real Interval RealInnerProductSpace ContDiff

section PotentialAndFreq

@[simp, grind =]
theorem phiPotential_of_one_lt_abs {κ₂ u : ℝ} (hu : 1 < |u|) :
    phiPotential κ₂ u = κ₂ ^ 2 / 2 := by
  simp [phiPotential_def, not_le.mpr hu]

end PotentialAndFreq
end Papers.arxiv_2011_05246
end
end
