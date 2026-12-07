public section

noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

section ProductLeastSquares

variable {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
  (P_y : Measure Ω_y) (P_τ : Measure Ω_τ)
  [IsProbabilityMeasure P_y] [IsProbabilityMeasure P_τ]
  {d : ℕ} {T : ℝ}
  {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {x₀ : EuclideanSpace ℝ (Fin d)}

theorem populationMinimizer_ae_eq_denaturation
    {fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hτ_meas : Measurable τ)
    (hφ_meas : Measurable (φ x₀))
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hfStar_min : IsPopulationRiskMinimizer (P_y.prod P_τ)
      (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar) :
    ∀ᵐ p ∂(P_y.prod P_τ), fStar (y p.1 0) (τ p.2) = φ x₀ (τ p.2) := by
  have hfStar_lp : MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2)) 2 (P_y.prod P_τ) :=
    memLp_two_of_isPopulationRiskMinimizer P_y P_τ hAssump hτ_mem hτ_meas hφ_meas hy_lp hφ_lp
      hfStar_min
  rw [isPopulationRiskMinimizer_def] at hfStar_min
  rcases hfStar_min with ⟨hfStar_meas, hfStar_le⟩
  have hfStar_diff_lp :
      MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)) 2 (P_y.prod P_τ) :=
    hfStar_lp.sub hy_lp
  have hfStar_sq_int :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)‖ ^ 2)
        (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm hfStar_diff_lp.aestronglyMeasurable).mp hfStar_diff_lp
  have hφ_diff_lp :
      MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2) - y p.1 (τ p.2)) 2 (P_y.prod P_τ) :=
    hφ_lp.sub hy_lp
  have hφ_sq_int :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖φ x₀ (τ p.2) - y p.1 (τ p.2)‖ ^ 2) (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm hφ_diff_lp.aestronglyMeasurable).mp hφ_diff_lp
  have h_le_enn :
      ENNReal.ofReal
        (populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar) ≤
      ENNReal.ofReal
        (populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2)
          (fun _ t ↦ φ x₀ t)) := by
    rw [populationTimeAwareLoss_def, populationTimeAwareLoss_def,
      ofReal_integral_eq_lintegral_ofReal hfStar_sq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hφ_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hfStar_le (fun _ t ↦ φ x₀ t) (hφ_meas.comp measurable_snd)
  have h_le :
      populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar ≤
      populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2)
        (fun _ t ↦ φ x₀ t) :=
    (ENNReal.ofReal_le_ofReal_iff (by
      rw [populationTimeAwareLoss_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)).mp h_le_enn
  have h_pyth := populationTimeAwareLoss_pythagorean P_y P_τ hAssump hτ_mem hfStar_meas
    hy_lp hφ_lp hfStar_lp
  have h_diff_lp : MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)) 2
      (P_y.prod P_τ) := hfStar_lp.sub hφ_lp
  have h_diff_sq :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2)
        (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm h_diff_lp.aestronglyMeasurable).mp h_diff_lp
  have h_nonneg : 0 ≤ ∫ p, ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2 ∂(P_y.prod P_τ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_int_zero :
      (∫ p, ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2 ∂(P_y.prod P_τ)) = 0 := by linarith
  have h_ae_sq_zero :
      (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2) =ᵐ[P_y.prod P_τ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_diff_sq).mp h_int_zero
  filter_upwards [h_ae_sq_zero] with p hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))

end ProductLeastSquares
end Papers.arxiv_2405_01124
end
end
