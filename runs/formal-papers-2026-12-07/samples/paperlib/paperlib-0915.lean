@[expose] public section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

section HSequenceRate

theorem eventually_hausdorffDist_le_general_rate_of_isHSequence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hq : 2 ≤ Module.finrank ℝ E) {A : Set E} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (hAconv : Convex ℝ A) {r : ℝ} (hr : 0 < r) :
    ∃ Λ > 0, ∀ (P : ℕ → Set E) (ε : ℝ), IsHSequence A P r → ε ∈ Set.Ioo 0 1 →
      ∃ N : ℕ, ∀ k ≥ N,
        Metric.hausdorffDist (P k) A ≤
          (1 + ε) * Λ * (k : ℝ) ^ (1 / (1 - (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, R₂, hR₂, hstep⟩ := step_count_le_of_isHSequence hq hAne hAcpt hAconv hr
  let q := Module.finrank ℝ E
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub : 0 < (q : ℝ) - 1 := by linarith
  refine ⟨(2 * C₁) ^ (1 / ((q : ℝ) - 1)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro P ε hP ⟨hε0, _⟩
  let δ : ℝ := 1 - (1 + ε) ^ (1 - (q : ℝ))
  have hδ : 0 < δ := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  obtain ⟨K_high, hK_high⟩ := pow_unbounded_of_one_lt (Metric.hausdorffDist (P 0) A / R₂) one_lt_two
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K_high : ℝ) * C₂ / δ)
  refine ⟨max N₀ 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N₀ 1) hk
  have hkN₀ : (K_high : ℝ) * C₂ / δ < (k : ℝ) :=
    hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hk)
  rcases eq_or_lt_of_le (Metric.hausdorffDist_nonneg (s := P k) (t := A)) with hk0 | hhk
  · rw [← hk0]; positivity
  · have hband := hstep hP hK_high hk1 hhk
    have hK_lt : (K_high : ℝ) * C₂ < δ * (k : ℝ) :=
      ((div_lt_iff₀ hδ).mp hkN₀).trans_eq (mul_comm _ _)
    have hsub_ring : (1 - δ) * (k : ℝ) = (k : ℝ) - δ * (k : ℝ) := by ring
    have hrem : (1 - δ) * (k : ℝ) ≤ 2 * C₁ * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) := by
      linarith
    have h1δ : 1 - δ = (1 + ε) ^ (1 - (q : ℝ)) := by dsimp only [δ]; ring
    rw [h1δ] at hrem
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hpow_le : (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) ≤
        ((1 + ε) ^ ((q : ℝ) - 1)) * (2 * C₁ / (k : ℝ)) := by
      have hmul : (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
          ((1 + ε) ^ (1 - (q : ℝ)) * (k : ℝ)) ≤ 2 * C₁ := calc
        (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * ((1 + ε) ^ (1 - (q : ℝ)) * (k : ℝ))
            ≤ (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
                (2 * C₁ * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by gcongr
          _ = 2 * C₁ * ((Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
                (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by ring
          _ = 2 * C₁ := by rw [← Real.rpow_add hhk, show ((q : ℝ) - 1) + (1 - (q : ℝ)) = 0 by ring,
              Real.rpow_zero, mul_one]
      have hinv1 : ((1 + ε) ^ (1 - (q : ℝ)))⁻¹ = (1 + ε) ^ ((q : ℝ) - 1) := by
        rw [← Real.rpow_neg (by linarith), show -(1 - (q : ℝ)) = (q : ℝ) - 1 by ring]
      rw [← mul_div_assoc, le_div_iff₀ hk_pos]
      calc (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * (k : ℝ)
          = (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * ((1 + ε) ^ (1 - (q : ℝ)) * (k : ℝ)) *
              (1 + ε) ^ ((q : ℝ) - 1) := by
            rw [mul_assoc, mul_assoc ((1 + ε) ^ (1 - (q : ℝ))), mul_comm (k : ℝ),
              ← mul_assoc ((1 + ε) ^ (1 - (q : ℝ))), ← hinv1,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne', one_mul]
        _ ≤ 2 * C₁ * (1 + ε) ^ ((q : ℝ) - 1) := by gcongr
        _ = ((1 + ε) ^ ((q : ℝ) - 1)) * (2 * C₁) := by ring
    have hres :=
      Real.rpow_le_rpow (Real.rpow_nonneg hhk.le _) hpow_le (one_div_nonneg.mpr hq_sub.le)
    rw [← Real.rpow_mul hhk.le, mul_one_div_cancel hq_sub.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by linarith), mul_one_div_cancel hq_sub.ne', Real.rpow_one,
      Real.div_rpow (by positivity) hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
      show -(1 / ((q : ℝ) - 1)) = 1 / (1 - (q : ℝ)) by
        have h1q : (1 : ℝ) - (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := hq_sub.ne'
        field_simp; ring] at hres
    simpa [mul_assoc] using hres

end HSequenceRate
end Convex
end
