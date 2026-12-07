@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

namespace ScenarioTree

section Basic

variable {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N)

theorem prob_mul_transProb (n n' : N) : T.prob n * T.transProb n n' = T.prob n' :=
  mul_div_cancel₀ (T.prob n') (T.prob_pos n).ne'

end Basic
end ScenarioTree
end Papers.arxiv_2207_14779
end
