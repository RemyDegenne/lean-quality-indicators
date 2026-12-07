public section

namespace Papers.arxiv_2505_16037

open Filter MeasureTheory ProbabilityTheory

open scoped ENNReal

section IgnorabilityAndOverlap

variable {Ω X T : Type*}

theorem observedUtility_eq_sum_treatmentIndicator_mul [Fintype T] (A : Ω → T) (Ypot : Ω → T → ℝ)
    (ω : Ω) :
    observedUtility A Ypot ω = ∑ t : T, treatmentIndicator A t ω * Ypot ω t := by
  classical
  simp_rw [treatmentIndicator_eq_ite, ite_mul, one_mul, zero_mul]
  simp [observedUtility_apply]

end IgnorabilityAndOverlap
end Papers.arxiv_2505_16037
end
