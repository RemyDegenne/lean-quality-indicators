@[expose] public section

open Filter MeasureTheory

open scoped ENNReal Topology

namespace ProbabilityTheory

section PureDeathQueue

theorem tendsto_pureDeathClearingTime_of_tendsto_div {Z τ_seq : ℕ → ℕ} {z₀ τ μ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀))
    (hτ : Tendsto (fun n : ℕ ↦ (τ_seq n : ℝ) / (n : ℝ)) atTop (𝓝 τ))
    (hτ_pos : 0 < τ) (hτz : τ < z₀) (hμ : 0 < μ) :
    Tendsto (fun n ↦ pureDeathClearingTime μ (Z n) (τ_seq n)) atTop
      (𝓝 (Real.log (z₀ / τ) / μ)) := by
  have hz₀_pos : 0 < z₀ := hτ_pos.trans hτz
  have h_inv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hZ_shift : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) atTop (𝓝 z₀) := by
    simpa using hZ.add h_inv_n
  have hτ_shift : Tendsto (fun n : ℕ ↦ (τ_seq n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) atTop (𝓝 τ) := by
    simpa using hτ.add h_inv_n
  have h_ratio_shift : Tendsto (fun n : ℕ ↦ ((Z n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) /
      ((τ_seq n : ℝ) / (n : ℝ) + 1 / (n : ℝ))) atTop (𝓝 (z₀ / τ)) :=
    hZ_shift.div hτ_shift hτ_pos.ne'
  have h_ratio : Tendsto (fun n : ℕ ↦ ((Z n : ℝ) / (n : ℝ)) / ((τ_seq n : ℝ) / (n : ℝ)))
      atTop (𝓝 (z₀ / τ)) := hZ.div hτ hτ_pos.ne'
  have h_ratio_ne : z₀ / τ ≠ 0 := (div_pos hz₀_pos hτ_pos).ne'
  have h_low_lim : Tendsto (fun n : ℕ ↦ Real.log (((Z n : ℝ) + 1) / ((τ_seq n : ℝ) + 1)) / μ)
      atTop (𝓝 (Real.log (z₀ / τ) / μ)) := by
    refine (((Real.continuousAt_log h_ratio_ne).tendsto.comp h_ratio_shift).div_const μ).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact congr_arg (fun x ↦ Real.log x / μ) (by field_simp)
  have h_high_lim : Tendsto (fun n : ℕ ↦ Real.log ((Z n : ℝ) / (τ_seq n : ℝ)) / μ)
      atTop (𝓝 (Real.log (z₀ / τ) / μ)) := by
    refine (((Real.continuousAt_log h_ratio_ne).tendsto.comp h_ratio).div_const μ).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact congr_arg (fun x ↦ Real.log x / μ)
      (div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) (Z n : ℝ) (τ_seq n : ℝ))
  have hev_τ1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (τ_seq n : ℝ) :=
    (tendsto_natCast_atTop_of_tendsto_div_pos hτ hτ_pos).eventually (eventually_ge_atTop 1)
  have hev_mid1 : ∀ᶠ n : ℕ in atTop, (τ_seq n : ℝ) / (n : ℝ) < (τ + z₀) / 2 :=
    hτ.eventually (eventually_lt_nhds (by linarith))
  have hev_mid2 : ∀ᶠ n : ℕ in atTop, (τ + z₀) / 2 < (Z n : ℝ) / (n : ℝ) :=
    hZ.eventually (eventually_gt_nhds (by linarith))
  have hev_le : ∀ᶠ n : ℕ in atTop, τ_seq n ≤ Z n := by
    filter_upwards [hev_mid1, hev_mid2, eventually_ge_atTop (1 : ℕ)] with n h1 h2 hn
    have hlt : (τ_seq n : ℝ) < (Z n : ℝ) :=
      (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (h1.trans h2)
    exact_mod_cast hlt.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_lim h_high_lim ?_ ?_
  · filter_upwards [hev_le] with n hle
    exact log_div_le_pureDeathClearingTime hle hμ
  · filter_upwards [hev_τ1, hev_le] with n h1 hle
    exact pureDeathClearingTime_le_log_div (by exact_mod_cast h1) hle hμ

end PureDeathQueue
end ProbabilityTheory
end
