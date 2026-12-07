public section

noncomputable section

open MeasureTheory Set TauCeti.Manifold PaperLib.Geometry.Integral.GeodesicXRayTransform

open scoped Bundle ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.Riemannian

section PotentialUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) (c : ℝ) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) := by
  rw [← potentialAttenuation_const_mul 𝓘(ℝ, E) c ψ]
  exact isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle hdim hr
    ((contMDiff_const (c := c)).mul hψ)

end PotentialUniqueness
end PaperLib.Geometry.Riemannian
end
end
