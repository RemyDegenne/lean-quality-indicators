public section

open Set TopologicalSpace UniformSpace

open scoped ENNReal NNReal

namespace Metric

namespace PrecompactClosed

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

theorem totallyBounded (A : PrecompactClosed X) : TotallyBounded (A : Set X) := A.totallyBounded'

end PseudoMetric
end PrecompactClosed
end Metric
end
