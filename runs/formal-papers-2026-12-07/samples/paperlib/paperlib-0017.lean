public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti.Probability

open scoped InnerProductSpace Matrix Topology

namespace Metric

theorem integral_id_uniformScaledSphereMeasure (N : ℕ) :
    ∫ x, x ∂uniformScaledSphereMeasure N = 0 :=
  integral_odd_uniformScaledSphereMeasure (fun _ ↦ rfl)

end Metric
end
end
