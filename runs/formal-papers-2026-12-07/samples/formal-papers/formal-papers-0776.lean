public section

noncomputable section

open scoped BigOperators ENNReal NNReal

open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2302_10170

theorem hammingSymbolDist_le_one (u v : ZMod 2) : hammingSymbolDist u v ≤ 1 := by
  unfold hammingSymbolDist
  split_ifs <;> norm_num

end Papers.arxiv_2302_10170
end
end
