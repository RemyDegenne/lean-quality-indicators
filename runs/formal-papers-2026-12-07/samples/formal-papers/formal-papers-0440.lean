public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal

namespace Papers.arxiv_2605_23260

theorem linearizedSirVar_gamma {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L) :
    linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L =
      (M_eff / L ^ 2) * (1 + (M_eff + 1) / L) := by
  unfold linearizedSirVar
  have hM_ne : M_eff ≠ 0 := hM.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hM_ne, hL_ne]

end Papers.arxiv_2605_23260
end
end
