public section

namespace Papers.arxiv_2305_08086

open Finset SimpleGraph PreAbstractSimplicialComplex DiscreteVectorField

open scoped ContinuousMap

@[simp, grind =]
theorem inducedPrefixGraph_adj {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n))
    {u v : Fin k} :
    (inducedPrefixGraph hk G).Adj u v ↔ G.Adj (Fin.castLE hk u) (Fin.castLE hk v) := by
  rw [inducedPrefixGraph_def, SimpleGraph.comap_adj]

end Papers.arxiv_2305_08086
end
