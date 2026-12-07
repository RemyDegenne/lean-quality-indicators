public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section WeightedSupNorm

variable {E : Type*}

section InWeightedSupSpaceAPI

variable [MeasurableSpace E]

theorem InWeightedSupSpace.bdd {V f : E → ℝ} (hf : InWeightedSupSpace V f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x := hf.2

end InWeightedSupSpaceAPI
end WeightedSupNorm
end ProbabilityTheory
end
end
