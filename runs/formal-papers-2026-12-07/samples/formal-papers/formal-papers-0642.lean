public section

open Finset Function Relation

namespace Papers.arxiv_2207_08232

section FiberwiseEvolution

variable {V : Type*} {d : ℕ}

@[simp, grind =] theorem mem_alg1ActiveFinset_iff [Fintype V] (G : Digraph V)
    (st : QuantizedConsensusState V d) (j : V) :
    j ∈ alg1ActiveFinset G st ↔ 0 < alg1PostReceiveZ G st j := by
  classical simp [alg1ActiveFinset_def]

end FiberwiseEvolution
end Papers.arxiv_2207_08232
end
