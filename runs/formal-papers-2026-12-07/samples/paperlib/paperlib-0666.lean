public section

open Matrix Set

open scoped Matrix ComplexOrder

namespace PaperLib.Optimization

section TraceHadamardCompression

theorem trace_diagonal_conjTranspose_mul_diagonal_mul {M : Type*} [Fintype M] [DecidableEq M]
    (P Q : Matrix M M ℂ) (v : M → ℂ) :
    ((diagonal v)ᴴ * P * diagonal v * Q).trace = star v ⬝ᵥ ((P ⊙ Qᵀ) *ᵥ v) := by
  have h := dotProduct_vecMul_hadamard P Qᵀ (star v) v
  rw [dotProduct_mulVec]
  refine Eq.trans ?_ h.symm
  congr 1
  rw [diagonal_conjTranspose, transpose_mul, transpose_transpose, diagonal_transpose]
  simp only [Matrix.mul_assoc]

end TraceHadamardCompression
end PaperLib.Optimization
end
