public section

namespace Matrix

open scoped Kronecker ComplexConjugate InnerProductSpace

section ContractSpecial

variable {R n₁ n₂ m₁ m₂ : Type*}

@[simp, grind =] theorem conjTranspose_kroneckerRightContract [CommSemiring R] [StarRing R]
    [Fintype n₁] [Fintype n₂] (A : Matrix n₁ n₂ R) (Y : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    (kroneckerRightContract A Y)ᴴ = kroneckerRightContract Aᴴ Yᴴ :=
  conjTranspose_kroneckerLeftContract A (Y.submatrix Prod.swap Prod.swap)

end ContractSpecial
end Matrix
end
