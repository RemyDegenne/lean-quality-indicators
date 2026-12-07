public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Limits

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace StructuredArrow

variable {B : Type u₂} [Category.{v₂} B] {T : Type u₃} [Category.{v₃} T]

@[simp, grind =]
theorem isTerminalMk_from_right (X : T) {R : B ⥤ T} {b₀ : B} (hb : IsTerminal b₀)
    (hR : IsTerminal (R.obj b₀)) (Z : StructuredArrow X R) :
    ((isTerminalMk X hb hR).from Z).right = hb.from Z.right :=
  hb.hom_ext _ _

end StructuredArrow
end PaperLib.CategoryTheory
end
