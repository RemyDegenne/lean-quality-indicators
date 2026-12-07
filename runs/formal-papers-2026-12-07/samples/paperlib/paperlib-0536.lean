public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData

open PaperLib.Module.Grassmannian

namespace Module.Grassmannian

section FlagPairAndIncidence

universe u

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (k₁ k₂ : ℕ)

variable {R M k₁ k₂}

attribute [local instance] pairSectionsAlgebra

variable (R M k₁ k₂)

variable {R M k₁ k₂}

theorem isEmpty_incidenceFlagScheme_of_lt (h : k₁ < k₂) :
    IsEmpty (incidenceFlagScheme R M k₁ k₂) := ⟨fun x ↦ by
  let X := incidenceFlagScheme R M k₁ k₂
  let κ := X.residueField x
  let φR : CommRingCat.of R ⟶ κ :=
    Spec.preimage (X.fromSpecResidueField x ≫ incidenceFlagToSpec R M k₁ k₂)
  let : Algebra R κ := φR.hom.toAlgebra
  have hκ : X.fromSpecResidueField x ≫ incidenceFlagToSpec R M k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by
    change _ = Spec.map (CommRingCat.ofHom φR.hom); rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact Nat.not_le_of_gt h
    (le_of_nested_toSubmodule ((incidenceFlagHomEquiv R M k₁ k₂ κ).symm ⟨_, hκ⟩).2)⟩

end FlagPairAndIncidence
end Module.Grassmannian
end
