@[expose] public section

namespace Papers.arxiv_0910_2005

open MeasureTheory ProbabilityTheory Filter Topology

open scoped BigOperators ENNReal

@[simp] theorem selfRandDecode_selfRandEncodeSkip {n : ℕ} [NeZero n]
    (s : CellState n) (x : ZMod n) : selfRandDecode (selfRandEncodeSkip s x) = x := by
  unfold selfRandEncodeSkip
  split_ifs with h
  · exact h
  · exact selfRandDecode_selfRandEncode s x

end Papers.arxiv_0910_2005
end
