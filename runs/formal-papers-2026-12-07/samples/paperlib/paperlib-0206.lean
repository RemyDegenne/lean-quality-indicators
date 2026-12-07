@[expose] public section

namespace AsaiTensorFactorization.SymmetricExteriorSplit

open Matrix Polynomial

section AsaiOperators

variable {n : ℕ} {C : Type*} [CommRing C]

theorem symmSquareEnd_mul (g h : Matrix (Fin n) (Fin n) C) :
    symmSquareEnd (g * h) = (symmSquareEnd g).comp (symmSquareEnd h) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp [transpose_mul, Matrix.mul_assoc]

end AsaiOperators
end AsaiTensorFactorization.SymmetricExteriorSplit
end
