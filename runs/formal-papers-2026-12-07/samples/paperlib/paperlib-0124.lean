public section

open Filter Finset Asymptotics

open scoped Topology BigOperators

namespace DifferenceEquation

section Helpers

theorem tendsto_pow_nat_mul_rpow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * q ^ n) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one K hq0 hq1

end Helpers
end DifferenceEquation
end
