public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold MeasureTheory Set Topology VectorField

open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix

namespace TauCeti.Manifold

section WarpedCylinder

variable (p : ℝ) [hp : Fact (0 < p)]

section GeneralWarpedCylinder

variable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)

theorem hasConstantSectionalCurvature_warpedCylinderMetric_of_ode
    {κ : ℝ} (hode : ∀ x : ℝ, deriv (deriv f) x = -κ * f x) :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))
        (WithMetric (warpedCylinderMetric p f hf hf_pos))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) κ := by
  rw [hasConstantSectionalCurvature_iff]; intro q
  have hq := hasSectionalCurvatureAt_warpedCylinderMetric p f hf hf_pos q
  rwa [show -deriv (deriv f) q.ofWithMetric.1 / f q.ofWithMetric.1 = κ by
    rw [hode q.ofWithMetric.1]; field_simp [(hf_pos q.ofWithMetric.1).ne']] at hq

end GeneralWarpedCylinder
end WarpedCylinder
end TauCeti.Manifold
end
end
