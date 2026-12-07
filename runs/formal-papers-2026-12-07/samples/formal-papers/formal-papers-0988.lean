public section

namespace Papers.arxiv_2107_14237

theorem kdvResidual_invertWave_kdvThreeSoliton_eq_zero {α β A₁ A₂ A₃ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t) ≠ 0) :
    kdvResidual (-α) β (invertWave (kdvThreeSoliton α β A₁ A₂ A₃)) x t = 0 := by
  rw [kdvResidual_invertWave,
    kdvResidual_kdvThreeSoliton_eq_zero hα hβ hA₁ hA₁₂ hA₂₃ hθ₂ hden₂, neg_zero]

end Papers.arxiv_2107_14237
end
