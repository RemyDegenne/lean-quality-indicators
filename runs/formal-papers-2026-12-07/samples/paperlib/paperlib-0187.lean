@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace CategoryTheory.SimplicialCategory

section Homotopy

universe v u u'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace Homotopy

section Calculus

variable {W X Y Z : C}

@[simp]
lemma edgeEquiv_apply_edge (f g : X ⟶ Y) (H : Homotopy f g) : (edgeEquiv f g H).edge = H.edge := rfl

end Calculus
end Homotopy
end Homotopy
end CategoryTheory.SimplicialCategory
end
