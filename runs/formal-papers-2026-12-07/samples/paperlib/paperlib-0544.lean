public section

universe u v w w₁ w₂ w₃

open scoped DirectSum

namespace Algebra.Filtration

section BimoduleFiltration

variable {R : Type u} {A : Type v}
  [CommRing R] [Ring A] [_root_.Algebra R A]

theorem IsGoodBimoduleFiltration.isGoodModuleFiltration {B : Type w} [AddCommGroup B] [Module R B]
    [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B] [IsScalarTower R A B]
    {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)] {d : ℕ} {Γ : ℕ → Submodule R B}
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (h : IsGoodBimoduleFiltration F d Γ) : IsGoodModuleFiltration F Γ :=
  (isGoodModuleFiltration_iff F Γ).mpr ⟨h.compatible.exhaustive, h.2⟩

end BimoduleFiltration
end Algebra.Filtration
end
