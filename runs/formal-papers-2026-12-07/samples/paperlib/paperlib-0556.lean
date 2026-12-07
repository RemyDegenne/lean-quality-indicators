@[expose] public section

open scoped Matrix

namespace NumericalAnalysis

section StackedBlockMul

variable {s n R : Type*} [Fintype s] [Fintype n]

@[simp] theorem blockMatrixOf_mul [NonUnitalNonAssocSemiring R] (M N : s → s → Matrix n n R) :
    blockMatrixOf M * blockMatrixOf N = blockMatrixOf fun i j ↦ ∑ k : s, M i k * N k j := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, blockMatrixOf_apply, Fintype.sum_prod_type, Matrix.sum_apply]

end StackedBlockMul
end NumericalAnalysis
end
