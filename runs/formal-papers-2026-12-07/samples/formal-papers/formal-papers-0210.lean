public section

namespace Papers.arxiv_2506_09667

open Finset Function SimpleGraph

theorem hGraph_adj_hD_hE (k : ℕ) : (HGraph k).Adj (hD k) (hE k) :=
  ((hTupleMap_injective_and_adj k).2 3 4).mpr (by decide)

end Papers.arxiv_2506_09667
end
