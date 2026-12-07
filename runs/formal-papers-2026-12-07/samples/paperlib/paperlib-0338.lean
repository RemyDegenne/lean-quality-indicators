@[expose] public section

open Filter MeasureTheory Metric Set

open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Semicontinuity

variable {X F : Type*} [PseudoMetricSpace X] [ENorm F]

@[fun_prop]
theorem measurable_nontangentialMaximalFunction [MeasurableSpace X] [OpensMeasurableSpace X]
    (β : ℝ) (u : X × ℝ → F) :
    Measurable (nontangentialMaximalFunction β u) :=
  (lowerSemicontinuous_nontangentialMaximalFunction β u).measurable

end Semicontinuity
end MeasureTheory
end
