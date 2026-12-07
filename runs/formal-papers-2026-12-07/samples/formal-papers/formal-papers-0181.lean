public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set

open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

section RiskTheorems

theorem twoClusterAdaptiveEstimator_mse_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (G₁ : Finset (Fin m))
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ))
    {μ₁ μ₂ θ₀Star : EuclideanSpace ℝ (Fin d)} {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {θ₀₁ θ₀₂ : Ω → EuclideanSpace ℝ (Fin d)} {θ₁ θ₂ θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ₀₁ : Measurable θ₀₁) (hθ₀₂ : Measurable θ₀₂)
    (hθ₁_meas : ∀ k, Measurable (θ₁ k)) (hθ₂_meas : ∀ k, Measurable (θ₂ k))
    (hθ₃_meas : ∀ k, Measurable (θ₃ k))
    (hindep02 : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P)
    (hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P)
    (hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P)
    (hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P)
    (hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P)
    {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₀₂ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ) Cτ σ P)
    (hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ) Cτ σ P)
    (hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ) Cτ σ P) :
    Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator hd (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterRiskConst Cτ c_bal *
          (twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            σ ^ 2 * twoClusterTildeDelta m d + σ ^ 2) := by
  let infCand : Ω → ℝ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦
    ‖twoClusterCandidates hd (θ₀₁ ω) (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) j -
      θ₀Star‖ ^ 2)
  obtain ⟨_, _, hinf_int⟩ := infCand_meas_and_integrable hd hθ₀₁ hθ₁_meas hθ₂_meas hθ₃_meas
    hCτ hσ hsubg₀₁
  obtain ⟨hint_ad, hsel_le⟩ := threeWayValidationSelector_mse_le hd hθ₀₁ hθ₀₂ hθ₁_meas hθ₂_meas
    hθ₃_meas hindep02 hCτ hσ (fun a ha t ht ↦ (hsubg₀₂ a ha).measureReal_gt_le ht) hinf_int
  refine ⟨hint_ad, hsel_le.trans ?_⟩
  let M_cl := twoClusterOracleRateMin d m 1 σ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖
  let K_inf : ℝ := (8 * Cτ / c_bal + 4) * (1 + 10 * twoClusterRecoveryConst Cτ c_bal / c_bal) +
    (32 * Cτ + 1)
  have hM_nn : 0 ≤ M_cl := twoClusterOracleRateMin_nonneg d m 1 σ _ _
  have hΔ_nn : 0 ≤ twoClusterTildeDelta m d := twoClusterTildeDelta_nonneg hm hd
  have hrec_pos := twoClusterRecoveryConst_pos hCτ hc_bal
  have hinf_bound : ∫ ω, infCand ω ∂P ≤ K_inf * (M_cl + σ ^ 2 * twoClusterTildeDelta m d) := by
    by_cases hsep : (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
        twoClusterTildeDelta m d ≤ ‖μ₁ - μ₂‖ ^ 2
    · have hc1 := twoClusterAdaptiveEstimator_infCand_case1_le hd hm G₁ hc_bal hbal hθ₁ hθ₂
        hθ₀₁ hθ₁_meas hθ₂_meas hθ₃_meas hindep12 hindep₁ hindep₃ hCτ hσ hsubg₀₁ hsubg₁ hsubg₂
        hsubg₃ hsep
      have hc_M : 8 * Cτ / c_bal + 2 ≤ K_inf := by
        dsimp only [K_inf]
        have h1 : 0 ≤ (8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) := by
          positivity
        nlinarith
      have hc_Δ : 32 * Cτ + 1 ≤ K_inf := by
        dsimp only [K_inf]
        have h1 : 0 ≤ (8 * Cτ / c_bal + 4) *
            (1 + 10 * twoClusterRecoveryConst Cτ c_bal / c_bal) := by positivity
        linarith
      have h1 : (8 * Cτ / c_bal + 2) * M_cl ≤ K_inf * M_cl :=
        mul_le_mul_of_nonneg_right hc_M hM_nn
      have h2 : (32 * Cτ + 1) * σ ^ 2 * twoClusterTildeDelta m d ≤
          K_inf * (σ ^ 2 * twoClusterTildeDelta m d) := by
        rw [mul_assoc (32 * Cτ + 1)]
        exact mul_le_mul_of_nonneg_right hc_Δ (by positivity)
      linarith
    · push Not at hsep
      have hc2 := twoClusterAdaptiveEstimator_infCand_case2_le hd hm G₁ hc_bal hbal hθ₁ hθ₂
        hθ₀₁ hθ₁_meas hθ₂_meas hθ₃_meas hindep01_3 hindep₃ hCτ hσ hsubg₀₁ hsubg₃ hsep
      have hsub : (8 * Cτ / c_bal + 4) *
          (M_cl + (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) * σ ^ 2 *
            twoClusterTildeDelta m d) ≤
          K_inf * (M_cl + σ ^ 2 * twoClusterTildeDelta m d) := by
        have hA_nn : 0 ≤ 10 * twoClusterRecoveryConst Cτ c_bal / c_bal := by positivity
        have hK_ge : 8 * Cτ / c_bal + 4 ≤ K_inf := by
          dsimp only [K_inf]
          have h1 : 0 ≤ (8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) := by
            positivity
          have h2 : 0 ≤ 32 * Cτ + 1 := by positivity
          nlinarith
        have hK_ge2 : (8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal) ≤
            K_inf := by
          dsimp only [K_inf]
          have h1 : 0 ≤ (8 * Cτ / c_bal + 4) := by positivity
          have h2 : 0 ≤ 32 * Cτ + 1 := by positivity
          nlinarith
        rw [mul_add, mul_add]
        have hm1 : (8 * Cτ / c_bal + 4) * M_cl ≤ K_inf * M_cl :=
          mul_le_mul_of_nonneg_right hK_ge hM_nn
        have hm2 : (8 * Cτ / c_bal + 4) * ((10 * twoClusterRecoveryConst Cτ c_bal / c_bal) *
            σ ^ 2 * twoClusterTildeDelta m d) ≤ K_inf * (σ ^ 2 * twoClusterTildeDelta m d) := by
          rw [show (8 * Cτ / c_bal + 4) * ((10 * twoClusterRecoveryConst Cτ c_bal / c_bal) *
              σ ^ 2 * twoClusterTildeDelta m d) =
              ((8 * Cτ / c_bal + 4) * (10 * twoClusterRecoveryConst Cτ c_bal / c_bal)) *
                (σ ^ 2 * twoClusterTildeDelta m d) by ring]
          exact mul_le_mul_of_nonneg_right hK_ge2 (by positivity)
        linarith
      exact hc2.trans hsub
  have hlog3 : Real.log 3 + 1 ≤ 3 := by linarith [log_three_lt_two_risk]
  have hpen_le : 32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (Real.log 3 + 1) ≤
      96 * (msCalibConst Cτ) ^ 2 * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hlog3 (by positivity)).trans_eq (by ring)
  have hrisk_eq : twoClusterRiskConst Cτ c_bal = 2 * K_inf + 96 * (msCalibConst Cτ) ^ 2 := by
    rw [twoClusterRiskConst_def]
  have hK_nn : 0 ≤ K_inf := by dsimp only [K_inf]; positivity
  rw [hrisk_eq]
  have h1 : 0 ≤ (2 * K_inf) * σ ^ 2 := by positivity
  have h2 : 0 ≤ (96 * (msCalibConst Cτ) ^ 2) * (M_cl + σ ^ 2 * twoClusterTildeDelta m d) := by
    positivity
  change 2 * (∫ ω, infCand ω ∂P) + 32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (Real.log 3 + 1) ≤ _
  linarith

end RiskTheorems
end Papers.arxiv_2605_09471
end
end
