@[expose] public section

open Filter Finset MeasureTheory Real Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section BahadurMoMCVaR

theorem measureReal_bahadurMomCVaR_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B N n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ)
    {α ε L γ M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hlip : ∀ c, |c - rvValueAtRisk μ α (X 0)| ≤ ε →
      |cdf (μ.map (X 0)) c - α| ≤ L * |c - rvValueAtRisk μ α (X 0)|)
    (hγ : 0 < γ) (hM : 0 ≤ M)
    (hN : 8 * ε / ((1 - α) * γ) < (N : ℝ))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
        M ((1 - α) * γ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) -
        cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
          M ((1 - α) * γ))) :
    μ.real {ω | γ + L * ε ^ 2 / (1 - α) ≤
        |bahadurMomCVaR K B α X_corr ω - rvExpectedShortfall μ α (X 0)|} ≤
      μ.real {ω | ε < |momVaR K B α X_corr ω - rvValueAtRisk μ α (X 0)|} +
        rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
              M ((1 - α) * γ))
          (natProcessAlphaMixing X μ (q * B)) := by
  simpa only [bahadurMomCVaR_apply] using
    measureReal_plugInMomCVaR_sub_ge_le_rio hB hX_meas hX_id hX_int hα hε hlip hγ hM hN hcorr
      hΔ hq1 hqK (momVaR K B α X_corr)

end BahadurMoMCVaR
end Papers.arxiv_2610_15974
end
