@[expose] public section

namespace Papers.arxiv_2505_18633

open Filter MeasureTheory Set Topology

open scoped ContDiff InnerProductSpace Laplacian

theorem scaledSpacetimeCutoffPow_eq_one_on_half_box {n : ℕ} {R p' t : ℝ}
    (hR : 0 < R) (ht : t ≤ R / 2) {x : Space n} (hx : ‖x‖ ≤ R / 2) :
    scaledSpacetimeCutoffPow R p' t x = 1 := by
  have ht' : t / R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hx' : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul, div_le_div_iff₀ hR
      (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp [scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, timeCutoff_eq_one_of_le ht',
    spaceCutoff_eq_one_of_norm_le hx']

end Papers.arxiv_2505_18633
end
