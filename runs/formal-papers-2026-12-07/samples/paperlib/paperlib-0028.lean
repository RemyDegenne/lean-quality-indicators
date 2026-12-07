@[expose] public section

open Filter MeasureTheory Set

open scoped InnerProductSpace NNReal Topology

namespace ProbabilityTheory.AdaptiveHuber

section HuberLossBasic

theorem huberLoss_le_mul_abs {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : huberLoss γ u ≤ γ * |u| := by
  by_cases h : |u| ≤ γ
  · rw [huberLoss_of_abs_le h, ← sq_abs u]
    nlinarith [abs_nonneg u]
  · rw [huberLoss_of_lt_abs (lt_of_not_ge h)]
    linarith [sq_nonneg γ]

end HuberLossBasic
end ProbabilityTheory.AdaptiveHuber
end
