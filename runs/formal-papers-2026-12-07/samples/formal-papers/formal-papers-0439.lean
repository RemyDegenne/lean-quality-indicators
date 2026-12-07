public section

namespace Papers.arxiv_2106_03138

open Matrix

open scoped Matrix InnerProductSpace

section BlockExtensionAndQRP

namespace PartialPivotedQR

section ExtendBlockProps

variable {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : s ≤ m} {hsn : s ≤ n}
  (P : PartialPivotedQR A s hsm hsn) {k : ℕ}
  (hsm' : s + k ≤ m) (hsn' : s + k ≤ n) (σ : Equiv.Perm (Fin (n - s)))

theorem minSingularValue_extendBlock_R₁₁ :
    (P.extendBlock hsm' hsn' σ).R₁₁.minSingularValue =
      (fromBlocks P.R₁₁ (P.blockTopLead hsn' σ) 0
        (P.blockUpperT hsm' hsn' σ)).minSingularValue := by
  rw [extendBlock_R₁₁, minSingularValue_submatrix_equiv]

end ExtendBlockProps
end PartialPivotedQR
end BlockExtensionAndQRP
end Papers.arxiv_2106_03138
end
