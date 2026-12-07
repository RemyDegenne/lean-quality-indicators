public section

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

attribute [instance] LaxTensorCategory.instCategory LaxTensorCategory.instMonoidal
  LaxTensorCategory.instSymmetric LaxTensorCategory.instLaxBraided

attribute [instance] LaxTensorFunctor.instLaxBraided LaxTensorFunctor.instIsMonoidal

attribute [instance] LaxTensorNatTrans.instIsMonoidal

section OfCommMon

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [SymmetricCategory K]

namespace LaxTensorCategory

variable (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K)

theorem ofCommMon_def (B : CommMon t.obj) :
    t.ofCommMon B = { functor := t.ofCommMonFunctor B, compat := t.ofCommMonCompat B } := rfl

end LaxTensorCategory
end OfCommMon
end CategoryTheory
end
