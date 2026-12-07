public section

open scoped InnerProductSpace Kronecker Matrix

namespace Matrix

section BlockBanded

variable {R : Type*} {n m : ℕ}

theorem kronecker_isBlockwiseBanded_of_hasRectBandwidth [Semiring R]
    {Y : Matrix (Fin n) (Fin n) R} {Z : Matrix (Fin m) (Fin m) R} {q : ℕ}
    (hZ : Z.HasRectBandwidth q) :
    (Y ⊗ₖ Z).IsBlockwiseBanded q := fun i j k l hkl ↦ by
  simp only [Matrix.of_apply, kroneckerMap_apply, hZ k l hkl, mul_zero]

end BlockBanded
end Matrix
end
