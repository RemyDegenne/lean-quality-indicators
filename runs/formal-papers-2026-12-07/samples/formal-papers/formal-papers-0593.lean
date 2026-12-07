public section

noncomputable section

open Complex

open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2405_05056

attribute [scoped instance] instFrobeniusNormedAddCommGroup

attribute [scoped instance] instFrobeniusInnerProductSpace

scoped instance instFiniteDimensionalComplete {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] : CompleteSpace V :=
  FiniteDimensional.completeSpace ℂ V

section FuzzyGeometry01

@[simp] theorem fuzzyDiracOp_apply {N : ℕ} (H X : Matrix (Fin N) (Fin N) ℂ) :
    fuzzyDiracOp H X = H * X - X * H := by
  ext i j
  simp only [fuzzyDiracOp, sub_apply, matLeftMulCLM_apply, matRightMulCLM_apply,
    matLeftMul_apply, matRightMul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm (H k j) (X i k)

end FuzzyGeometry01
end Papers.arxiv_2405_05056
end
end
