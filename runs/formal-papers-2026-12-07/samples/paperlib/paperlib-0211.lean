public section

open CategoryTheory Category Limits FintypeCat

namespace PaperLib.FintypeCat

universe u

section ConcretePushout

variable {Y X Z W : FintypeCat.{u}}

@[simp, grind =] theorem pushoutMonicEquiv_symm_inr (f : Y ⟶ X) {g : Y ⟶ Z}
    (hg : Function.Injective g) (z : { z : Z // z ∉ Set.range g }) :
    (pushoutMonicEquiv f hg).symm (Sum.inr z) = Quot.mk _ (Sum.inr z.1) := (rfl)

end ConcretePushout
end PaperLib.FintypeCat
end
