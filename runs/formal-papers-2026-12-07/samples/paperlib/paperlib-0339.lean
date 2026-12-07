public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Submodule

open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace

namespace RKHS

namespace Add'

section SumAPI

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₁ X V] [RKHS 𝕜 H₂ X V]

variable (H₁ H₂)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem sumLeftCLM_def (h₁ : H₁) :
    sumLeftCLM H₁ H₂ h₁ = Submodule.Quotient.mk (WithLp.toLp 2 (h₁, (0 : H₂))) := by
  simp [sumLeftCLM]

end SumAPI
end Add'
end RKHS
end
end
