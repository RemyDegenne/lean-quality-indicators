public section

open Finset Nat

section AnalyticHowardAndKernel

open Complex Topology

open scoped Interval NNReal

namespace Complex

theorem kummerM_one_two_two_pi_mul_I : kummerM 1 2 (2 * Real.pi * I) = 0 := by
  rw [kummerM_one_two two_pi_I_ne_zero, exp_two_pi_mul_I, sub_self, zero_div]

end Complex
end AnalyticHowardAndKernel
end
