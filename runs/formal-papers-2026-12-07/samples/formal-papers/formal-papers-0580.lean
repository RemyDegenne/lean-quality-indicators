public section

open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_1908_01131

theorem tensor4MulMat_commutationTensor_transpose {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    tensor4MulMat (commutationTensor m n) Aᵀ = A := by
  ext i j; simp [commutationTensor, Matrix.one_apply]

end Papers.arxiv_1908_01131
end
