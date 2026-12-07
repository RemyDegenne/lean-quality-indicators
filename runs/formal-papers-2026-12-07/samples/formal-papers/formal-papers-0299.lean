@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2402_07111

theorem expectedNextAge_eq_integral_stepKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) :
    expectedNextAge n q p b i = ∫ j, (j.1 : ℝ) ∂(stepKernel n q p b i) := by
  rw [expectedNextAge_def, stepKernel_def, Kernel.ofPMF_apply, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transProb_eq_fst_pmf_toReal, smul_eq_mul, mul_comm]

end Papers.arxiv_2402_07111
end
