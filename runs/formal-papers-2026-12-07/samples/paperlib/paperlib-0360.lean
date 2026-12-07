public section

namespace PaperLib.ProfiniteMassey

open TauCeti Subgroup _root_.ProfiniteMassey

attribute [local instance 2000] Ring.toAddCommGroup

section Presentation

namespace DemushkinVariationGroup

variable (p d q : ℕ) (idx₁ idx₂ : Fin (2 * d))

theorem gen_def (i : Fin (2 * d)) :
    gen p d q idx₁ idx₂ i =
      presentedProP.of p (demushkinVariationRelators p d q idx₁ idx₂) i := by rfl

end DemushkinVariationGroup
end Presentation
end PaperLib.ProfiniteMassey
end
