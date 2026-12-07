public noncomputable section

open scoped ComplexConjugate Function InnerProductSpace

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

section SimultaneousHeckeSpectrum

variable {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

theorem heckeJointEigenspace_orthogonalFamily {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) :
    OrthogonalFamily ℂ (fun χ : ℋ → ℂ => heckeJointEigenspace T χ)
      (fun χ : ℋ → ℂ => (heckeJointEigenspace T χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hSymm

end SimultaneousHeckeSpectrum
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
end
