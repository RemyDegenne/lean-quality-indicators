public section

open Filter MeasureTheory Set Topology

open scoped ENNReal NNReal

namespace Dynamics.NonautonomousRandom

section RandomAttractors

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]

theorem existsUnique_randomCompactAttractor_of_absorbing (θ : Ω ≃ᵐ Ω)
    (φ : RandomDynamicalCocycle Ω X θ) {𝒟 : Set (Ω → Set X)} {K : Ω → Set X}
    (h𝒟 : ∀ ⦃D₁ D₂ : Ω → Set X⦄, D₂ ∈ 𝒟 → (∀ ω, D₁ ω ⊆ D₂ ω) → D₁ ∈ 𝒟)
    (hK_mem : K ∈ 𝒟)
    (hK_compact : ∀ ω, IsCompact (K ω))
    (hK_abs : IsRandomAbsorbing θ φ 𝒟 K) :
    ∃! A : Ω → Set X, IsRandomCompactAttractor θ φ 𝒟 A :=
  ⟨randomPullbackOmegaLimit θ φ K,
    isRandomCompactAttractor_randomPullbackOmegaLimit θ φ h𝒟 hK_mem hK_compact hK_abs,
    fun _ hA ↦ hA.eq_of_isRandomCompactAttractor
      (isRandomCompactAttractor_randomPullbackOmegaLimit θ φ h𝒟 hK_mem hK_compact hK_abs)⟩

end RandomAttractors
end Dynamics.NonautonomousRandom
end
