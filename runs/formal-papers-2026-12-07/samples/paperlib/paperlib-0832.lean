public section

namespace LieAlgebra

section PoissonType

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem isPoissonTypeMul_def (μ : L →ₗ[R] L →ₗ[R] L) :
    IsPoissonTypeMul μ = (IsTransposedPoissonMul μ ∧
      (∀ x y : L, μ x y ∈ LieAlgebra.center R L) ∧
      (∀ x ∈ derivedSeries R L 1, ∀ y : L, μ x y = 0)) := rfl

end PoissonType
end LieAlgebra
end
