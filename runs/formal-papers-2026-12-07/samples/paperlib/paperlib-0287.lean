public section

noncomputable section

namespace TauCeti

open Filter Real Set

open scoped ContDiff Topology

theorem exists_deriv_tricomiModeProfile_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃lam t : ℝ⦄, 0 < lam → 0 ≤ t →
      c₁ * lam ^ (2 / (m + 2)) *
          (1 + (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) ^ (m / (2 * (m + 2))) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) ≤
        |deriv (tricomiModeProfile m lam) t| ∧
      |deriv (tricomiModeProfile m lam) t| ≤
        c₂ * lam ^ (2 / (m + 2)) *
          (1 + (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) ^ (m / (2 * (m + 2))) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) := by
  have hexp : 1 - tricomiModeOrder m - 1 / 2 = m / (2 * (m + 2)) := by
    rw [tricomiModeOrder_def]; field_simp [(by linarith : m + 2 ≠ 0)]; ring
  set σ : ℝ := m / (2 * (m + 2)); set t₁ : ℝ := ((m + 2) / 2) ^ (2 / (m + 2))
  set d₁ : ℝ := -deriv (tricomiModeProfile m 1) t₁; set s₁ : ℝ := -tricomiModeInitSlope m 1
  set A : ℝ := tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1)
  have hd₁ : 0 < d₁ := neg_pos.mpr (deriv_tricomiModeProfile_neg hm zero_lt_one t₁)
  have hs₁ : 0 < s₁ := neg_pos.mpr (tricomiModeInitSlope_neg hm zero_lt_one)
  have hA : 0 < A :=
    mul_pos (tricomiModeNormConst_pos hm) (rpow_pos_of_pos (tricomiPhaseExp_pos hm) _)
  refine ⟨min (A * Real.exp (-1) * (2 : ℝ) ^ (-|σ|)) (d₁ * (2 : ℝ) ^ (-|σ|)), by positivity,
    max (A * √(2 * Real.pi) * Real.exp ((1 - tricomiModeOrder m) ^ 2 / 2) * (2 : ℝ) ^ |σ|)
      (s₁ * Real.exp 1 * (2 : ℝ) ^ |σ|), by positivity, fun lam t hlam ht ↦ ?_⟩
  have hlpow : 0 < lam ^ (2 / (m + 2)) := rpow_pos_of_pos hlam _
  exact tricomi_global_sandwich (s := s₁) hA hlpow hd₁
    (mul_nonneg (mul_nonneg (by positivity) hlam.le) (rpow_nonneg ht _)) hexp
    (fun hz1 ↦ by rw [abs_of_neg (deriv_tricomiModeProfile_neg hm hlam t),
      deriv_tricomiModeProfile_pos_phase hm hlam (pos_of_phase_ge_one ht rfl hz1 hm),
      neg_neg, tricomiPhaseExp_def]; rfl)
    (fun hz1 ↦ by
      rw [abs_of_neg (deriv_tricomiModeProfile_neg hm hlam t),
        deriv_tricomiModeProfile_scaling hm hlam t, ← mul_neg]
      refine ⟨mul_le_mul_of_nonneg_left (neg_le_neg_iff.mpr
          ((deriv_tricomiModeProfile_strictMonoOn hm zero_lt_one).monotoneOn
            (mul_nonneg hlpow.le ht) (rpow_pos_of_pos (by positivity) _).le
            (scale_le_threshold_of_phase_lt_one hm hlam ht hz1))) hlpow.le,
        mul_le_mul_of_nonneg_left (by
          have h := abs_deriv_tricomiModeProfile_le hm zero_lt_one (lam ^ (2 / (m + 2)) * t)
          rwa [abs_of_neg (deriv_tricomiModeProfile_neg hm zero_lt_one _)] at h) hlpow.le⟩)

end TauCeti
end
end
