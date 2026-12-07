open _root_.CategoryTheory

open MonoidalCategory BraidedCategory

public section

universe v u w

namespace PaperLib.CategoryTheory

namespace MonoidalCore

section Groupoid

variable {C : Type u} [Category.{v} C]

variable (C)

@[simp, grind =] lemma toCore_map_iso {X Y : MonoidalCore C} (f : X ⟶ Y) :
    ((toCore C).map f).iso = f.iso := rfl

end Groupoid
end MonoidalCore
end PaperLib.CategoryTheory
end
