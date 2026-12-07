public section

noncomputable section

open Filter Topology

open scoped BigOperators Matrix NNReal ENNReal

namespace Matrix

section InducedVecOpNormTheory

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype n]

omit [Fintype n] in
theorem inducedVecOpNorm_mul_le [Fintype l] [Fintype m] [Finite n] {v₁ : (l → 𝕜) → ℝ}
    {v₂ : (m → 𝕜) → ℝ} {v₃ : (n → 𝕜) → ℝ} (hv₁ : IsVectorNorm 𝕜 v₁) (hv₂ : IsVectorNorm 𝕜 v₂)
    (hv₃ : IsVectorNorm 𝕜 v₃) (A : Matrix n m 𝕜) (B : Matrix m l 𝕜) :
    inducedVecOpNorm v₁ v₃ (A * B) ≤
      inducedVecOpNorm v₂ v₃ A * inducedVecOpNorm v₁ v₂ B := by
  refine inducedVecOpNorm_le_of_forall hv₁ (A * B)
    (mul_nonneg (inducedVecOpNorm_nonneg hv₂ hv₃ A)
      (inducedVecOpNorm_nonneg hv₁ hv₂ B)) fun x ↦ ?_
  calc v₃ ((A * B) *ᵥ x) = v₃ (A *ᵥ (B *ᵥ x)) := by rw [mulVec_mulVec]
    _ ≤ inducedVecOpNorm v₂ v₃ A * v₂ (B *ᵥ x) := apply_le_inducedVecOpNorm_mul hv₂ hv₃ A _
    _ ≤ inducedVecOpNorm v₂ v₃ A * (inducedVecOpNorm v₁ v₂ B * v₁ x) :=
        mul_le_mul_of_nonneg_left (apply_le_inducedVecOpNorm_mul hv₁ hv₂ B x)
          (inducedVecOpNorm_nonneg hv₂ hv₃ A)
    _ = (inducedVecOpNorm v₂ v₃ A * inducedVecOpNorm v₁ v₂ B) * v₁ x := by ring

end InducedVecOpNormTheory
end Matrix
end
end
