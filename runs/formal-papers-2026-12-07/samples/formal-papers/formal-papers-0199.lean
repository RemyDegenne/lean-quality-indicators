@[expose] public section

open CategoryTheory Topology

universe u v

namespace Papers.arxiv_2307_06256

namespace BinaryGTopCat

section Category

variable {G : Type u} [Monoid G] [TopologicalSpace G]

@[simp]
theorem hom_id {X : BinaryGTopCat.{u, v} G} :
    (𝟙 X : X ⟶ X).hom = BiEquivariantMap.id X.action := rfl

end Category
end BinaryGTopCat
end Papers.arxiv_2307_06256
end
