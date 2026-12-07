@[expose] public section

open Set

open scoped Pointwise

namespace Dynamics

section QuadraticCone

variable {n k : ℕ}

theorem isComplementedCone_quadraticCone_diagonal {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    (hneg : Fintype.card {i : Fin n // d i < 0} = k) :
    IsComplementedCone k (quadraticCone (Matrix.diagonal d)) :=
  isComplementedCone_quadraticCone_of_isUnit_det (Matrix.isHermitian_diagonal d)
    (isUnit_det_diagonal_of_ne_zero hd) ((card_eigenvalues_diagonal d (· < 0)).trans hneg)

end QuadraticCone
end Dynamics
end
