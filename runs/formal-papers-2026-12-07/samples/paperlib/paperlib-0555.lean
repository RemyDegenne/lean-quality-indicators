public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal RealInnerProductSpace

namespace Optimization.Stochastic.Core

section ParametersAndMeasure

theorem svrgContractionFactor_pos {L μ η : ℝ} {m : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ) (hη : 0 < η)
    (hηL : 2 * L * η < 1) (hm : 0 < m) : 0 < svrgContractionFactor L μ η m := by
  rw [svrgContractionFactor_def]
  have h1 : 0 < 1 - 2 * L * η := sub_pos.2 hηL
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have ht1 : 0 < (μ * η * (1 - 2 * L * η) * m)⁻¹ := by positivity
  have ht2 : 0 ≤ 2 * L * η / (1 - 2 * L * η) := by positivity
  linarith

end ParametersAndMeasure
end Optimization.Stochastic.Core
end
end
