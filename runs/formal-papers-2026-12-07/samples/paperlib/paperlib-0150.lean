public section

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u v

namespace CategoryTheory.MonoidalActionEnrichedInterop

open CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open scoped ComonObj

section RightComodLeftAction

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

section TensorComodObjFunctor

attribute [local instance] rightComodMonoidalLeftAction

@[simp] lemma tensorComodObjFunctor_map_hom {H : V} [ComonObj H] (M : RightComod V H)
    {X Y : V} (f : X ⟶ Y) : ((tensorComodObjFunctor M).map f).hom = f ▷ M.X := rfl

end TensorComodObjFunctor
end RightComodLeftAction
end CategoryTheory.MonoidalActionEnrichedInterop
end
