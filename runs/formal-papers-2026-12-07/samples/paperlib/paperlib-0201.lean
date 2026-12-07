@[expose] public section

namespace SimpleGraph

section KDomination

variable {V : Type*}

theorem kDominationNumber_one_eq_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.kDominationNumber 1 = G.dominationNumber := by
  rw [kDominationNumber_def, Digraph.kDominationNumber_def, G.dominationNumber_def]
  congr 1; ext m
  simp only [Digraph.isKDominatingFinset_iff_coe, ← isKDominatingSet_def, isKDominatingSet_one_iff]

end KDomination
end SimpleGraph
end
