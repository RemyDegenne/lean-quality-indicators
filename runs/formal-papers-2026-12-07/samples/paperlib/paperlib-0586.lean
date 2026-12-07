@[expose] public section

open Filter MeasureTheory Set Topology

open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section VolumeRegularity

namespace HasTwoScaleVolumeRegularity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {α₁ α₂ : ℝ}

lemma alpha_one_pos (h : HasTwoScaleVolumeRegularity μ α₁ α₂) : 0 < α₁ := h.1

end HasTwoScaleVolumeRegularity
end VolumeRegularity
end ProbabilityTheory
end
