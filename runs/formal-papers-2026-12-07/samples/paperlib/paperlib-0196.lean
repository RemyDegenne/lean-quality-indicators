@[expose] public section

open Matrix

open scoped Matrix

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [CommRing E]

theorem det_sigmaConjTranspose {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    (A : Matrix n n E) :
    (sigmaConjTranspose σ A).det = σ A.det := by
  rw [sigmaConjTranspose_def, Matrix.det_transpose]
  exact (RingHom.map_det σ A).symm

end UnitaryShimura.RallisDoubling
end
