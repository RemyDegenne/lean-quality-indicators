public section

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

section SpatialTensorTransport

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

theorem spatialTensorStarAlgHom_def {B₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    (π₁ : B₁ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (π₂ : B₂ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) :
    spatialTensorStarAlgHom π₁ π₂ = (exists_spatialTensor_starAlgHom π₁ π₂).choose := rfl

end SpatialTensorTransport
end VonNeumannAlgebra
end
