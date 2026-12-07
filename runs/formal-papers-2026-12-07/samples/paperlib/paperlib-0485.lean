@[expose] public section

open scoped GradedAlgebra

namespace HomogeneousIdeal

section Semiring

variable {ι A B C σ τ ψ : Type*} [Semiring A] [Semiring B] [Semiring C]
  [SetLike σ A] [SetLike τ B] [SetLike ψ C]
  [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [AddSubmonoidClass ψ C]
  [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} {𝒞 : ι → ψ}
  [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

theorem orderIsoOfGradedRingEquiv_sSup (e : 𝒜 ≃+*ᵍ ℬ) (𝒮 : Set (HomogeneousIdeal 𝒜)) :
    orderIsoOfGradedRingEquiv e (sSup 𝒮) = ⨆ I ∈ 𝒮, orderIsoOfGradedRingEquiv e I :=
  (orderIsoOfGradedRingEquiv e).map_sSup 𝒮

end Semiring
end HomogeneousIdeal
end
