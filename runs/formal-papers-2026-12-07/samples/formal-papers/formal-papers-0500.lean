public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_39144

section CovarianceSummability

theorem nuclearNorm_GammaLag_zero_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Matrix.nuclearNorm (GammaLag P π ξ 0) ≤ b ^ 2 := by
  have h0 := GammaLag_nat_eq_integral_kernelPow hnoise 0
  simp only [Nat.cast_zero, pow_zero, Kernel.one_def, Kernel.id_apply] at h0
  have hdir : ∀ z : Z, (∫ u, ξ u ∂Measure.dirac z : EuclideanSpace ℝ (Fin d)) = ξ z := fun z ↦
    integral_dirac' _ _ hnoise.hξ_meas.stronglyMeasurable
  simp_rw [hdir] at h0
  rw [h0]
  have hint_mat := integrable_vecMulVec_euclidean (μ := π) hnoise.hξ_meas hnoise.hξ_meas
    hnoise.hξ_bdd hnoise.hξ_bdd
  have hint_norm : Integrable (fun z ↦ Matrix.nuclearNorm (Matrix.vecMulVec (ξ z) (ξ z))) π :=
    integrable_of_meas_bdd (C := b ^ 2)
      (Matrix.continuous_nuclearNorm.measurable.comp
        (measurable_vecMulVec_euclidean hnoise.hξ_meas hnoise.hξ_meas))
      fun z ↦ by
        rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg _), nuclearNorm_vecMulVec_euclidean]
        nlinarith [hnoise.hξ_bdd z, norm_nonneg (ξ z)]
  calc Matrix.nuclearNorm (∫ z, Matrix.vecMulVec (ξ z) (ξ z) ∂π)
      ≤ ∫ z, Matrix.nuclearNorm (Matrix.vecMulVec (ξ z) (ξ z)) ∂π :=
        nuclearNorm_integral_le_integral_nuclearNorm π hint_mat hint_norm
    _ ≤ ∫ _ : Z, b ^ 2 ∂π :=
        integral_mono_ae hint_norm (integrable_const _) (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [nuclearNorm_vecMulVec_euclidean]
          nlinarith [hnoise.hξ_bdd z, norm_nonneg (ξ z)])
    _ = b ^ 2 := by simp

end CovarianceSummability
end Papers.arxiv_2609_39144
end
end
