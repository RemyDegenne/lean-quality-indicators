@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Topology

namespace Combinatorics.Analytic

@[simp]
theorem complexPgf_zero (μ : Measure ℕ) : complexPgf μ 0 = (μ.real {0} : ℂ) := by
  rw [complexPgf_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

end Combinatorics.Analytic
end
