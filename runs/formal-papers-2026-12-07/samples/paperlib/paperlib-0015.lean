public section

universe w w' v v' v'' u u' u''

namespace CategoryTheory

open Category Limits Preadditive ZeroObject Pretriangulated Triangulated

namespace Triangulated

section ThickSubcategory

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ThickSubcategory

variable {C}

@[ext]
theorem ext {P Q : ThickSubcategory C} (h : ∀ X : C, P.carrier X ↔ Q.carrier X) : P = Q :=
  Subtype.ext (funext fun X ↦ propext (h X))

end ThickSubcategory
end ThickSubcategory
end Triangulated
end CategoryTheory
end
