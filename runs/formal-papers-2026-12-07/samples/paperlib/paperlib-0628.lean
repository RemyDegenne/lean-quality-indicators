public section

open CategoryTheory Opposite Bicategory

universe v' u' v u

namespace PaperLib.CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Pseudofunctor PaperLib.CategoryTheory.Presheaf

open scoped _root_.CategoryTheory.Pseudofunctor.StrongTrans

section IsoClassPresheaf

variable {C : Type u} [Category.{v} C]

@[elab_as_elim] theorem IsoClass.ind {ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {X : C}
    {motive : IsoClass ℱ X → Prop} (h : ∀ x : ℱ.obj (.mk (op X)), motive (IsoClass.mk x))
    (c : IsoClass ℱ X) : motive c := _root_.Quotient.ind h c

end IsoClassPresheaf
end PaperLib.CategoryTheory.Pseudofunctor
end
