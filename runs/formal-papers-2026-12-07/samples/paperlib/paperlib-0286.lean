@[expose] public section

section SubmoduleFunctorOperations

open CategoryTheory Limits

universe w u v₁ u₁

namespace CategoryTheory

namespace SubmoduleFunctor

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]
  {F F₁ F₂ : C ⥤ ModuleCat.{w} R}

lemma span_def (V : C) (x : F.obj V) :
    span V x =
      mk (fun U ↦ Submodule.span R (Set.range fun f : V ⟶ U ↦ F.map f x)) (span V x).2 := rfl

end SubmoduleFunctor
end CategoryTheory
end SubmoduleFunctorOperations
end
