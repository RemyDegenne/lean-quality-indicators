public section

open Matrix

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
  NNReal ENNReal

namespace Papers.arxiv_2409_04146

section PathMatrices

theorem isHermitian_pathLMatrix (n : ℕ) (d z : Fin (n - 1) → ℝ) :
    (pathLMatrix n d z).IsHermitian :=
  isHermitian_symTridiag n 0 (fun i ↦ d i * z i)

end PathMatrices
end Papers.arxiv_2409_04146
end
