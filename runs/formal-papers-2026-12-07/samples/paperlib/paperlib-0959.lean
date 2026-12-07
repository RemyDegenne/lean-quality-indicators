public section

open Opposite Simplicial PaperLib.CategoryTheory

namespace CategoryTheory

namespace ReflexiveCategory

@[reassoc] theorem δ_comp_refl {n : ℕ} (i : Fin (n + 2)) :
    δ i ≫ (refl (n + 1)).hom = (refl n).hom ≫ δ i.rev := by rw [δ, δ]; ext <;> simp

end ReflexiveCategory
end CategoryTheory
end
