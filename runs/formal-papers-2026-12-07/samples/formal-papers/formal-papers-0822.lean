public section

namespace Papers.arxiv_2211_00292

open scoped BigOperators InnerProductSpace Matrix MatrixOrder

open Finset Matrix

theorem inner_le_linftyNorm_mul_l1Norm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ ≤ linftyNorm u * EuclideanSpace.l1Norm v :=
  le_trans (le_abs_self _) (abs_inner_le_linftyNorm_mul_l1Norm u v)

end Papers.arxiv_2211_00292
end
