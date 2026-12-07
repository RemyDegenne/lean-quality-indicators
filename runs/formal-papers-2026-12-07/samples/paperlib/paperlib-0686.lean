public section

namespace RepresentationTheory.SymmetricGroup

open TauCeti TauCeti.YoungTableau

open Equiv (Perm)

open MonoidAlgebra (single invLinearEquiv)

open YoungDiagram (ofPartition card_ofPartition)

section FinNTransport

variable (R : Type*) [CommRing R]

theorem invLinearEquiv_permAlgCongr {m n : ℕ} (h : m = n) (x : MonoidAlgebra R (Perm (Fin m))) :
    invLinearEquiv R _ (permAlgCongr R h x) = permAlgCongr R h (invLinearEquiv R _ x) := by
  ext σ; simp only [MonoidAlgebra.coeff_invLinearEquiv, coeff_permAlgCongr]; rfl

end FinNTransport
end RepresentationTheory.SymmetricGroup
end
