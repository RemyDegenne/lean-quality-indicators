@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties.UnitarySignatureTorus

open Matrix

open scoped Matrix TensorProduct

theorem offDiagEmbed_mem_splitEndo (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (r s : ℕ) (p : Matrix (Fin r) (Fin s) M × Matrix (Fin s) (Fin r) M) :
    offDiagEmbed R M r s p ∈ splitEndoSubmodule R M r s :=
  ⟨rfl, rfl⟩

end AlgebraicGeometry.AbelianVarieties.UnitarySignatureTorus
end
