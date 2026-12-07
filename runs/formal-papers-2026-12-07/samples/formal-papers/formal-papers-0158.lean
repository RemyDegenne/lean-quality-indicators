public section

open Filter Matrix Set

open scoped Kronecker Topology

namespace Papers.arxiv_2308_07187

section MatrixOps

theorem directSumMat_mul_directSumMat {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₂) (Fin k₂) ℝ)
    (C : Matrix (Fin k₁) (Fin n₁) ℝ) (D : Matrix (Fin k₂) (Fin n₂) ℝ) :
    directSumMat A B * directSumMat C D = directSumMat (A * C) (B * D) := by
  rw [directSumMat_def, directSumMat_def, directSumMat_def, reindex_mul,
    Matrix.fromBlocks_multiply]; simp

end MatrixOps
end Papers.arxiv_2308_07187
end
