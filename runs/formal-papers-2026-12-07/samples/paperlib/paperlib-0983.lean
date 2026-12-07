public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section Homomorphisms

namespace CSystemIso

variable {CC : Type u₁} [Category.{v₁} CC] [CSystemCat CC]

variable {DD : Type u₂} [Category.{v₂} DD] [CSystemCat DD]

variable {EE : Type u₃} [Category.{v₃} EE] [CSystemCat EE]

@[simp]
lemma self_trans_symm (e : CSystemIso CC DD) : e.trans e.symm = CSystemIso.refl CC := by
  ext1; exact e.hom_inv_id

end CSystemIso
end Homomorphisms
end PaperLib.CategoryTheory
end
