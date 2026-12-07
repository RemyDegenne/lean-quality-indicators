public section

open Matrix MvPolynomial

open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

section Polarization

variable {R : Type*} [CommRing R]

theorem quad_hessianMatrix (f : BinaryQuadraticForm R) (u : Fin 2 → R) :
    u ⬝ᵥ (f.hessianMatrix *ᵥ u) = 2 * f.eval (u 0) (u 1) := by
  rw [dotProduct_mulVec_hessianMatrix, polarForm_self]

end Polarization
end TauCeti.BinaryQuadraticForm
end
