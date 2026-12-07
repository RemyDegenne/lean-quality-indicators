public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

section ActiveColoredGraph

variable {V : Type*}

@[simp, grind =]
lemma activeColoredGraph_adj {G : SimpleGraph V} {D : Set V}
    {x y : ↑(amberSet G D ∪ beigeSet G D)} :
    (activeColoredGraph G D).Adj x y ↔
      G.Adj x.1 y.1 ∧ (x.1 ∈ amberSet G D ∨ y.1 ∈ amberSet G D) := by
  rw [activeColoredGraph_def, induce_adj, coloredGraph_adj]

end ActiveColoredGraph
end Papers.arxiv_2505_01815
end
