public section

namespace Papers.arxiv_2603_17553

noncomputable section

open scoped InnerProductSpace ENNReal

universe u

section DeficiencyVectors

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)

theorem inner_limitCircleState_eq (η : HermitianHS F) :
    ⟪limitCircleState ket, η⟫_ℝ = (⟪limitCircleVec ket, η.toCLM (limitCircleVec ket)⟫_ℂ).re :=
  inner_rankOneSelf ket (limitCircleVec ket) η

end DeficiencyVectors
end
end Papers.arxiv_2603_17553
end
