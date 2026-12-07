public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization

open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

section TangentAndInflexions

variable {F : Type*} [Field F] [Fintype F]

@[simp] theorem tangentMatrix_mirrorMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    tangentMatrix hq (mirrorMatrix hq A) = (tangentMatrix hq A)⁻¹ := by
  rw [tangentMatrix_def, tangentMatrix_def, mirrorMatrix_mirrorMatrix, mul_inv_rev, inv_inv]

end TangentAndInflexions
end Papers.arxiv_2610_09672
end
