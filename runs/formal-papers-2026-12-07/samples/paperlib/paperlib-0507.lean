@[expose] public section

open Filter Function MeasureTheory Metric Set Topology

open scoped Convolution NNReal

namespace Metric

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem IsModulusLipschitz.uniformContinuous {ω : ℝ → ℝ} {f : X → Y}
    (hf : IsModulusLipschitz ω f) (hω : Real.IsContinuityModulus ω) :
    UniformContinuous f :=
  uniformContinuousOn_univ.mp (hf.uniformContinuousOn hω)

end PseudoMetric
end Metric
end
