@[expose] public section

namespace SimpleGraph

section EliminationAndPerfection

variable {V α : Type*} {G : SimpleGraph V}

theorem IsThresholdGraph.isChordal (hG : G.IsThresholdGraph) : G.IsChordal := by
  rcases hG with ⟨w, t, rfl⟩
  exact weightedThresholdGraph.isChordal w t

end EliminationAndPerfection
end SimpleGraph
end
