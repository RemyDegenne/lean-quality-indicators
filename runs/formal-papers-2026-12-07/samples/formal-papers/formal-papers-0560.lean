public section

noncomputable section

namespace Papers.arxiv_2405_12342

open Filter MeasureTheory ProbabilityTheory Set Topology

open scoped ENNReal NNReal Topology

theorem uHat0_def (a φ : ℝ) (f : ℂ) (ω : ouTwoTimeSpace) :
    uHat0 a φ f ω = ouEquilibriumMean a φ f + ((ω.1.1 : ℂ) + (ω.1.2 : ℂ) * Complex.I) := by rfl

end Papers.arxiv_2405_12342
end
end
