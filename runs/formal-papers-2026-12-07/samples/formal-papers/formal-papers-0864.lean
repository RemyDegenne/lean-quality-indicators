public section

noncomputable section

open scoped BigOperators

open Finset Function InformationTheory ProbabilityTheory

namespace Papers.arxiv_2603_08651

theorem stretchedExpLog_stretchedExp {α γ y : ℝ} (hα : α < 1) (hγ : 0 < γ) (hy : 0 ≤ y) :
    stretchedExpLog α γ (stretchedExp α γ y) = y := by
  have h1α : 0 < 1 - α := by linarith
  have hv : 0 ≤ y / (1 - α) := div_nonneg hy h1α.le
  rw [stretchedExpLog_def, stretchedExp_def, Real.log_exp, mul_div_cancel_left₀ _ h1α.ne',
    ← Real.rpow_mul hv, mul_inv_cancel₀ hγ.ne', Real.rpow_one, mul_div_cancel₀ _ h1α.ne']

end Papers.arxiv_2603_08651
end
end
