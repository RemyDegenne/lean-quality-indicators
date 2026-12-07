public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators Matrix

namespace SymMat

variable {V W U : Type*}

lemma degree_directSum {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n) :
    (M.directSum N).degree = M.degree + N.degree := by
  rw [directSum, degree_reindex, degree_sum]

end SymMat
end Papers.arxiv_2309_05009
end
