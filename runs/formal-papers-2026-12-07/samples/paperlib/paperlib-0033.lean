public section

namespace PaperLib.CategoryTheory.Bicategory

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory _root_.CategoryTheory.Category
  _root_.CategoryTheory.Limits Opposite

universe w v u

section TwoKernels

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

theorem IsTwoCokernel.of_iso {A C Q : B} {f g : A ⟶ C} {q : C ⟶ Q}
    (hq : IsTwoCokernel f q) (e : f ≅ g) : IsTwoCokernel g q :=
  (isTwoKernel_op_iff q g).1 (((isTwoKernel_op_iff q f).2 hq).of_iso e.op2)

end TwoKernels
end PaperLib.CategoryTheory.Bicategory
end
