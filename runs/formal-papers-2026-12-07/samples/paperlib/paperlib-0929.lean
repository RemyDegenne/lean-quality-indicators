public section

open Matrix

namespace Representation

section Definitions

theorem orthogonalAlgebraStd_dotProduct (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    (m : ℕ) (g : Matrix.orthogonalGroup (Fin m) R) (v w : Fin m → K) :
    (orthogonalAlgebraStd R K m g v) ⬝ᵥ (orthogonalAlgebraStd R K m g w) = v ⬝ᵥ w := by
  rw [orthogonalAlgebraStd_apply_apply, orthogonalAlgebraStd_apply_apply]
  exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp
    (map_algebraMap_mem_orthogonalGroup g) v w

end Definitions
end Representation
end
