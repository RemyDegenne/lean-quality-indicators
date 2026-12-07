public section

namespace Papers.arxiv_2410_20064

open Filter

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

open Combinatorics (HasPolyWeightGrowth)

open Nat.Partition (distinctsSeries oddDistinctsSeries oddOverpartitionCount
  oddOverpartitionSeries oddsSeries pedCount pedSeries)

open PowerSeries (X expand)

open TauCeti (qPochhammerInf)

theorem oddOverpartitionCount_five_eq_choose_sum :
    oddOverpartitionCount 5 = (oddOverpartitionVal 5).choose 1 +
      (oddOverpartitionVal 4).choose 1 * (oddOverpartitionVal 1).choose 1 +
      (oddOverpartitionVal 3).choose 1 * (oddOverpartitionVal 2).choose 1 +
      (oddOverpartitionVal 3).choose 1 * (oddOverpartitionVal 1).choose 2 := by
  have hv (k) (hk : 1 ≤ k) := oddOverpartitionVal_of_pos hk
  rw [oddOverpartitionCount_five, hv 5 (by decide), hv 4 (by decide), hv 3 (by decide),
    hv 2 (by decide), hv 1 (by decide)]; decide

end Papers.arxiv_2410_20064
end
