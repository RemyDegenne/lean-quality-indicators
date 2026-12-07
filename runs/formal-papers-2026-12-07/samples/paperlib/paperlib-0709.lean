@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability TopologicalSpace WithLp

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section StationaryAdditiveDiffusion

namespace IsStationaryAdditiveDiffusion

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

theorem integrable_norm_zero (h : IsStationaryAdditiveDiffusion ℱ P b W X) :
    Integrable (fun ω ↦ ‖X 0 ω‖) P := h.2.2.2.2.2

end IsStationaryAdditiveDiffusion
end StationaryAdditiveDiffusion
end ProbabilityTheory
end
