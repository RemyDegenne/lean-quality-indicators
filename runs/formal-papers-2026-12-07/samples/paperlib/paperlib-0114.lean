public section

noncomputable section

open MeasureTheory Set Filter Metric Finset

open scoped NNReal ENNReal Topology BoxIntegral

namespace BoxIntegral

section VectorSublattice

variable {ι : Type*} [Fintype ι]

theorem integrable_riemann_of_continuousOn {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hc : ContinuousOn f (Box.Icc I)) :
    Integrable I IntegrationParams.Riemann f
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul :=
  integrable_of_continuousOn IntegrationParams.Riemann hc volume

end VectorSublattice
end BoxIntegral
end
end
