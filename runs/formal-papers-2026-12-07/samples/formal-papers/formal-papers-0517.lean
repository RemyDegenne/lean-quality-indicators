public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter

open scoped ENNReal NNReal ContDiff Topology

theorem cubeBumpConst_pos (k : ℕ) : 0 < cubeBumpConst k :=
  zero_lt_one.trans_le (one_le_cubeBumpConst k)

end Papers.arxiv_2405_15992
end
end
