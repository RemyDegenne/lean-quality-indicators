public section

noncomputable section

namespace Papers.arxiv_2206_10236

open Filter Finset FormalMultilinearSeries MeasureTheory ProbabilityTheory Real Set

open TauCeti.Probability

open scoped ENNReal NNReal Nat Topology

theorem isAltNormalPair_exB {α : ℝ} (hα : -1 < α) : IsAltNormalPair exB_p (exB_q α) 1 where
  t₀_pos := zero_lt_one
  p_nonneg n := by unfold exB_p; split_ifs <;> norm_num
  q_nonneg := exB_q_nonneg hα
  p_zero := by simp [exB_p]
  exists_q_pos := ⟨0, by simp [exB_q]⟩
  summable_p t ht0 ht1 := by
    have ht : |t| < 1 := by
      rw [abs_of_nonneg ht0]
      exact (ENNReal.ofReal_lt_one).mp ht1
    exact (hasSum_exB_p_mul_pow ht).summable
  summable_q t ht0 ht1 := by
    have ht : |t| < 1 := by
      rw [abs_of_nonneg ht0]
      exact (ENNReal.ofReal_lt_one).mp ht1
    exact (hasSum_exB_q_mul_pow α ht).summable
  unbounded_p M := by
    let c := max M 0 + 1
    let t := c / (1 + c)
    have hc_pos : 0 < c := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    refine ⟨t, ht0, ENNReal.ofReal_lt_one.mpr ht1, ?_⟩
    rw [powerSeriesFun_exB_p (by rwa [abs_of_nonneg ht0])]
    have hval : t / (1 - t) = c := by
      dsimp only [t]
      have h1 : 1 + c ≠ 0 := by positivity
      field_simp [h1]
      ring
    rw [hval]
    linarith [le_max_left M 0]

end Papers.arxiv_2206_10236
end
end
