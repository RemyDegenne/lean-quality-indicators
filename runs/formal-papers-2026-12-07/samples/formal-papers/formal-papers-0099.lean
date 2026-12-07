@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2506_16930

section AlternatingHarmonicPiecewise

@[simp] theorem altHarmonicPiecewise_zero : altHarmonicPiecewise 0 = 0 := by
  simp [altHarmonicPiecewise_def]

end AlternatingHarmonicPiecewise
end Papers.arxiv_2506_16930
end
end
