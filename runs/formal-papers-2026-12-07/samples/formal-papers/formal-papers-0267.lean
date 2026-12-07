@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped BigOperators Matrix

theorem existsUnique_cnStep_second (M : ℕ) (h ε : ℝ) (mob : ℝ → ℝ) (S₁ S₂ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (Φn Φhalf : Fin M × Fin M → ℝ)
    (hmob : ∀ p, 0 ≤ mob (Φhalf p)) :
    ∃! Φnext : Fin M × Fin M → ℝ,
      ∀ p : Fin M × Fin M,
        (Φnext p - Φn p) / τ -
          ε ^ 2 * mob (Φhalf p) *
            NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φnext + Φn)) p +
          allenCahnReaction mob (Φhalf p) +
          S₁ * ((Φnext p + Φn p) / 2 - Φhalf p) +
          S₂ * τ * (Φnext p - Φn p) = 0 := by
  have ha : 0 < 1 / τ + S₁ / 2 + S₂ * τ := by positivity
  let w : Fin M × Fin M → ℝ := fun p ↦ (1 / 2 : ℝ) * mob (Φhalf p)
  have hw : ∀ p, 0 ≤ w p := fun p ↦ mul_nonneg (by norm_num) (hmob p)
  let A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    (1 / τ + S₁ / 2 + S₂ * τ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) -
      weightedNeumannMatrix M h ε w
  have hunit : IsUnit A := NumericalAnalysis.isUnit_sub_of_diagDom
    (weightedNeumannMatrix_diag_nonpos M h ε hw)
    (weightedNeumannMatrix_diagDom M h ε hw) ha
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hunit
  let b : Fin M × Fin M → ℝ := fun p ↦
    (((1 / τ - S₁ / 2 + S₂ * τ) • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) +
      weightedNeumannMatrix M h ε w) *ᵥ Φn) p +
    S₁ * Φhalf p - allenCahnReaction mob (Φhalf p)
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨A⁻¹ *ᵥ b,
    (isCNStep_second_iff_matrix_eq M h ε mob S₁ S₂ hτ.ne' Φn Φhalf (A⁻¹ *ᵥ b)).2 hsol, ?_⟩
  intro U hU
  have hAU : A *ᵥ U = b := (isCNStep_second_iff_matrix_eq M h ε mob S₁ S₂ hτ.ne' Φn Φhalf U).1 hU
  rw [← Matrix.one_mulVec U, ← Matrix.nonsing_inv_mul A hdet, ← Matrix.mulVec_mulVec, hAU]

end Papers.arxiv_2310_19663
end
