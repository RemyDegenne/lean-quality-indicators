public section

open scoped ComplexOrder Matrix MatrixOrder

namespace Matrix

section SingularSubmatrices

variable {𝕜 : Type*} [RCLike 𝕜]

theorem rightSingularSubmatrix_def {m n : ℕ} (V : unitaryGroup (Fin n) 𝕜) {r : ℕ}
    (hr : r ≤ min m n) :
    rightSingularSubmatrix V hr =
      (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE (hr.trans (min_le_right m n))) :=
  rfl

end SingularSubmatrices
end Matrix
end
