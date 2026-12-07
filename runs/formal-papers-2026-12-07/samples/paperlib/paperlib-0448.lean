public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

section KernelPairDescent

variable {Y X Z W : Scheme.{u}}

@[reassoc (attr := simp)]
theorem comp_descOfIsLocallySplit {p : Y ⟶ X} (hp : IsLocallySplit p) {Z : Scheme.{u}}
    (g : Y ⟶ Z) (hg : IsKernelPairInvariant p g) :
    p ≫ descOfIsLocallySplit hp g hg = g := by
  refine Scheme.hom_ext_of_forall _ _ fun y ↦ ?_
  let x : X := p y
  refine ⟨p ⁻¹ᵁ chosenOpen hp x, mem_chosenOpen hp x, ?_⟩
  calc (p ⁻¹ᵁ chosenOpen hp x).ι ≫ (p ≫ descOfIsLocallySplit hp g hg)
      = ((p ⁻¹ᵁ chosenOpen hp x).ι ≫ p) ≫ descOfIsLocallySplit hp g hg :=
        (Category.assoc _ _ _).symm
    _ = (p.resLE (chosenOpen hp x) (p ⁻¹ᵁ chosenOpen hp x) le_rfl ≫ (chosenOpen hp x).ι) ≫
        descOfIsLocallySplit hp g hg := by rw [Scheme.Hom.resLE_comp_ι]
    _ = (p.resLE (chosenOpen hp x) (p ⁻¹ᵁ chosenOpen hp x) le_rfl ≫ chosenSection hp x) ≫ g := by
        rw [Category.assoc, descOfIsLocallySplit, ι_glueSections, Category.assoc]
    _ = (p ⁻¹ᵁ chosenOpen hp x).ι ≫ g := by
        refine hg.comp_eq ?_
        rw [Category.assoc, chosenSection_comp, Scheme.Hom.resLE_comp_ι]

end KernelPairDescent
end PaperLib.AlgebraicGeometry.Morphisms
end
