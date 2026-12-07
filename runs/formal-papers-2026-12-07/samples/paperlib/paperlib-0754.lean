public section

namespace SimpleGraph

section Witnesses

open Combinatorics.Chessboard

theorem adj_pathGraph_strongProd_three_four_witness :
    (pathGraph 3 ⊠ pathGraph 4).Adj ((0 : Fin 3), (0 : Fin 4)) ((1 : Fin 3), (1 : Fin 4)) ∧
      ¬ (pathGraph 3 ⊠ pathGraph 4).Adj
          ((0 : Fin 3), (0 : Fin 4)) ((2 : Fin 3), (1 : Fin 4)) := by
  decide

end Witnesses
end SimpleGraph
end
