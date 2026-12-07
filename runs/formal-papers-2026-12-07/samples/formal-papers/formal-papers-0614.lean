public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal Topology

@[simp]
theorem firstSuccessAttempt_apply (ω : ℕ → ℕ × ℕ) :
    firstSuccessAttempt ω = sInf {r : ℕ | (ω r).1 < (ω r).2} := by
  rfl

end Papers.arxiv_2609_16566
end
end
