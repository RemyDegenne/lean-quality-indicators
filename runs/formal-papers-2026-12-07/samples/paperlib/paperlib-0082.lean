public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

section SymplecticAdjoint

theorem sympAdjoint_charpoly {F : Type*} [CommRing F] {r : ℕ}
    (A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) :
    (sympAdjoint A).charpoly = A.charpoly := by
  dsimp only [sympAdjoint]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.J_mul_neg_J, Matrix.one_mul,
    Matrix.charpoly_transpose]

end SymplecticAdjoint
end PaperLib.Matrix
end
