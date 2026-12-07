public section

open Filter Function Matrix Set Topology

open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix MatrixGroups

namespace Matrix.ProjGenLinGroup

section Flattening

@[simp, grind =]
theorem matFlattenEquiv_blockMat {n : ℕ} {R : Type*} [CommSemiring R]
    (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    matFlattenEquiv n R (blockMat a M x ξ) = Fin.cons a (blockRestEquiv n R (M, x, ξ)) := by rfl

end Flattening
end Matrix.ProjGenLinGroup
end
