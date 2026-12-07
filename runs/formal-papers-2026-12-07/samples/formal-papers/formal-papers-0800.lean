public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set

open scoped ENNReal RealInnerProductSpace

section FixedTimeComplexity

theorem ringleader_fixedTime_ergodic_complexity {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    {σ L fStar ε : ℝ} {τ : Fin n → ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : HasJointSmoothness L (localObj loss μ))
    (hlow : HasLowerBound fStar (globalObj loss μ))
    (hτ : ∀ i : Fin n, 0 < τ i) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgap : 1 / 2 ≤ L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε) :
    let hclock := isWorkerClock_fixedCompTime hτ
    let arrival := clockArrival hn (fixedCompTime τ) hclock
    let γ := ringleaderStepsize n L ε (infHarmonicBatch arrival 1) σ
    ∃ R : ℕ, 0 < R ∧
      ((R * n : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (R * n),
          (∫ ω, ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ 1 x₀ k ω)‖ ^ 2
            ∂(sampleMeasure arrival μ)) ≤ ε ∧
      clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 (R * n - 1)) ≤
        240 * (L * suboptimalityGap (globalObj loss μ) fStar x₀ / ε *
          (maxComputeTime hn τ + avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
  intro hclock arrival γ
  have hfair : IsFairArrival arrival := isFairArrival_clockArrival hn hclock
  have hL_pos : 0 < L := (hasJointSmoothness_iff.1 hsmooth).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmax_pos : 0 < maxComputeTime hn τ := maxComputeTime_pos hn hτ
  have havg_pos : 0 < avgComputeTime τ := avgComputeTime_pos hn hτ
  set Δ := suboptimalityGap (globalObj loss μ) fStar x₀
  have hΔ_nn : 0 ≤ Δ := suboptimalityGap_nonneg_of_hasLowerBound hlow x₀
  set B := infHarmonicBatch arrival 1
  have hB_ge : maxComputeTime hn τ / (3 * avgComputeTime τ) ≤ B :=
    fixedTime_infHarmonicBatch_ge hn hτ
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (one_le_infHarmonicBatch hn hfair 1)
  set M : ℝ := 32 * L * Δ / ε +
    120 * (avgComputeTime τ / maxComputeTime hn τ) * L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)
  have hM_ge : 16 ≤ M := by
    have h1 : 16 ≤ 32 * L * Δ / ε := by
      have hmul : 32 * (1 / 2 : ℝ) ≤ 32 * (L * Δ / ε) :=
        mul_le_mul_of_nonneg_left hgap (by norm_num)
      have heq : 32 * (L * Δ / ε) = 32 * L * Δ / ε := by ring
      linarith
    have h2 : 0 ≤ 120 * (avgComputeTime τ / maxComputeTime hn τ) *
        L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2) := by positivity
    linarith
  set R : ℕ := Nat.ceil M
  have hR_ge16 : 16 ≤ R := by
    exact_mod_cast hM_ge.trans (Nat.le_ceil M)
  have hR_pos : 0 < R := by omega
  have hK_pos : 0 < R * n := Nat.mul_pos hR_pos hn
  have hM_le_R : M ≤ (R : ℝ) := Nat.le_ceil M
  have hR_lt : (R : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hinvB_le : B⁻¹ ≤ 3 * avgComputeTime τ / maxComputeTime hn τ := by
    have hpos : 0 < maxComputeTime hn τ / (3 * avgComputeTime τ) :=
      div_pos hmax_pos (mul_pos (by norm_num) havg_pos)
    simpa [inv_div] using inv_anti₀ hpos hB_ge
  have hK_req : 32 * (n : ℝ) * L * Δ / ε + 40 * L * Δ * σ ^ 2 / (B * ε ^ 2) ≤
      ((R * n : ℕ) : ℝ) := by
    have hterm2 : 40 * L * Δ * σ ^ 2 / (B * ε ^ 2) ≤
        (120 * (avgComputeTime τ / maxComputeTime hn τ) *
          L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * (n : ℝ) := by
      have heq1 : 40 * L * Δ * σ ^ 2 / (B * ε ^ 2) =
          (40 * L * Δ * σ ^ 2 / ε ^ 2) * B⁻¹ := by ring
      have heq2 : (120 * (avgComputeTime τ / maxComputeTime hn τ) *
            L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * (n : ℝ) =
          (40 * L * Δ * σ ^ 2 / ε ^ 2) * (3 * avgComputeTime τ / maxComputeTime hn τ) := by
        field_simp [hn_pos.ne', hmax_pos.ne', hε.ne']; ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hinvB_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hM_le_R hn_pos.le
    have heqM : M * (n : ℝ) = 32 * (n : ℝ) * L * Δ / ε +
        (120 * (avgComputeTime τ / maxComputeTime hn τ) *
          L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * (n : ℝ) := by
      dsimp only [M]; ring
    rw [heqM] at hmul
    push_cast
    linarith
  have hiter := ringleader_iteration_complexity hn hvar hsmooth hlow hfair hε hK_pos hK_req
  have htime : clockEventTime hn (fixedCompTime τ) hclock (stepEvent arrival 1 (R * n - 1)) ≤
      2 * (R : ℝ) * maxComputeTime hn τ :=
    fixedTime_rounds_time_le hn hτ le_rfl hR_pos
  have htime_bound : 2 * (R : ℝ) * maxComputeTime hn τ ≤
      240 * (L * Δ / ε * (maxComputeTime hn τ + avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
    have hR_le' : (R : ℝ) ≤ 34 * L * Δ / ε +
        120 * (avgComputeTime τ / maxComputeTime hn τ) * L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2) := by
      have hmul : 2 * (1 / 2 : ℝ) ≤ 2 * (L * Δ / ε) :=
        mul_le_mul_of_nonneg_left hgap (by norm_num)
      have h1_le : (1 : ℝ) ≤ 2 * L * Δ / ε := by
        have heq : 2 * (L * Δ / ε) = 2 * L * Δ / ε := by ring
        linarith
      have h34 : 32 * L * Δ / ε + 2 * L * Δ / ε = 34 * L * Δ / ε := by ring
      dsimp only [M] at hR_lt
      linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR_le' zero_le_two) hmax_pos.le
    have heq_lhs : 2 * (34 * L * Δ / ε + 120 * (avgComputeTime τ / maxComputeTime hn τ) *
          L * Δ * σ ^ 2 / ((n : ℝ) * ε ^ 2)) * maxComputeTime hn τ =
        68 * (L * Δ / ε * maxComputeTime hn τ) +
          240 * (L * Δ / ε * (avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by
      field_simp [hmax_pos.ne', hn_pos.ne', hε.ne']; ring
    have heq_rhs : 240 * (L * Δ / ε * (maxComputeTime hn τ +
          avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) =
        240 * (L * Δ / ε * maxComputeTime hn τ) +
          240 * (L * Δ / ε * (avgComputeTime τ * σ ^ 2 / ((n : ℝ) * ε))) := by ring
    have hfirst_nn : 0 ≤ L * Δ / ε * maxComputeTime hn τ := by positivity
    rw [heq_lhs] at hmul
    rw [heq_rhs]
    linarith [show 68 * (L * Δ / ε * maxComputeTime hn τ) ≤
      240 * (L * Δ / ε * maxComputeTime hn τ) by nlinarith]
  exact ⟨R, hR_pos, hiter, htime.trans htime_bound⟩

end FixedTimeComplexity
end Papers.arxiv_2509_22860
end
end
