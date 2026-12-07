public section

open MeasureTheory Real Set Filter

open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

section Definitions

theorem rosenthalSymmetricConst_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ rosenthalSymmetricConst p :=
  (rosenthalSymmetricConst_pos hp).le

end Definitions
end ProbabilityTheory
end
