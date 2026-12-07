@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits ConcreteCategory

namespace Subobject.Classifier

section PresheafClassifierForcing

variable {D : Type u} [Category.{v} D]

theorem presheaf_forces_eqPred_uliftYoneda_iff {c : D} {X : Dᵒᵖ ⥤ Type (max u v)}
    (a b : X.obj (Opposite.op c)) :
    (Presheaf.classifier D).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b))
        ((Presheaf.classifier D).eqPred X) ↔
      a = b := by
  rw [forces_eqPred_iff]
  exact uliftYonedaEquiv.{u}.symm.injective.eq_iff

end PresheafClassifierForcing
end Subobject.Classifier
end CategoryTheory
end
