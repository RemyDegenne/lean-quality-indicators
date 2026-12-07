open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2208_00312

namespace WeightedDigraph

variable {V : Type*}

@[simp]
theorem pathCost_nil (G : WeightedDigraph V) (u : G.Vertex) :
    G.pathCost (Quiver.Path.nil : Quiver.Path u u) = 0 :=
  Quiver.Path.addWeight_nil G.arrowWeight u

end WeightedDigraph
end Papers.arxiv_2208_00312
end
