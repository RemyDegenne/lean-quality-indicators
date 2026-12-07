public section

universe w v v₁ v₂ u u₁ u₂

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

namespace Cat

@[simp, grind =]
theorem toPreordAdj_unit_app (C : Type u) [Category.{u} C] :
    toPreordAdj.{u}.unit.app (_root_.CategoryTheory.Cat.of C) = (toHomPreorder C).toCatHom :=
  _root_.CategoryTheory.Cat.Hom.ext <| _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ @Subsingleton.elim _ (Preorder.subsingleton_hom (α := HomPreorder C) _ _) _ _)

end Cat
end PaperLib.CategoryTheory
end
