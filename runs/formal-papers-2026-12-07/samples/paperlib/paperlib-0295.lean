public section

namespace Matrix

open scoped Matrix Topology

section MatrixTwo

theorem matrixTwo_add {R : Type*} [Add R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matrixTwo a₁ b₁ c₁ d₁ + matrixTwo a₂ b₂ c₂ d₂ =
      matrixTwo (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end MatrixTwo
end Matrix
end
