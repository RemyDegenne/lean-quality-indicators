@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_00822

open Filter MeasureTheory PaperLib Set TopologicalSpace Topology WithLp

open scoped BigOperators InnerProductSpace Matrix

section UpperCholesky

theorem choleskyUpper_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    choleskyUpper M = hM.exists_isUpperTriangular_transpose_mul_self.choose := by
  classical
  simp [choleskyUpper, hM]

end UpperCholesky
end Papers.arxiv_2407_00822
end
end
