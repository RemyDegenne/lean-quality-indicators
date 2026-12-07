@[expose] public section

namespace Papers.«arxiv_2409_04456»

section OnlineBestFit

theorem minBinsILP_table1Case2 : minBinsILP 10 table1Sizes table1Case2Qty 14 = 4 :=
  le_antisymm (by simpa [table1Case2OptAssignment_isFeasible.2] using
      minBinsILP_le_binCount table1Case2OptAssignment_isFeasible.1)
    (minBinsILP_table1_lb (by simp [table1Sizes, table1Case2Qty, Fin.sum_univ_four]; norm_num))

end OnlineBestFit
end Papers.«arxiv_2409_04456»
end
