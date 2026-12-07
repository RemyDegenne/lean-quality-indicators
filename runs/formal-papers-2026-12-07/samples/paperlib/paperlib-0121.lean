public section

open scoped Matrix

namespace Matrix

section Symmetry

variable {ι : Type*} [Fintype ι]

theorem IsSymm.transpose_mul_add_mul {A D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    (Aᵀ * D + D * A).IsSymm := by
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hD.eq, add_comm]

end Symmetry
end Matrix
end
