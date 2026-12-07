public section

open Function Set Submodule

namespace RootPairing

section HomEquivWeyl

variable {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]

variable (P₁ : RootPairing ι₁ R M₁ N₁) (P₂ : RootPairing ι₂ R M₂ N₂)

@[simp, grind =] lemma weylGroupProdEquiv_symm_autProdHom (w₁ : P₁.weylGroup) (w₂ : P₂.weylGroup) :
    (weylGroupProdEquiv P₁ P₂).symm
        ⟨autProdHom P₁ P₂ (w₁, w₂),
          map_autProdHom_weylGroup_prod P₁ P₂ ▸ ⟨(w₁, w₂), ⟨w₁.2, w₂.2⟩, rfl⟩⟩ = (w₁, w₂) :=
  (weylGroupProdEquiv P₁ P₂).injective <| by rw [MulEquiv.apply_symm_apply]; rfl

end HomEquivWeyl
end RootPairing
end
