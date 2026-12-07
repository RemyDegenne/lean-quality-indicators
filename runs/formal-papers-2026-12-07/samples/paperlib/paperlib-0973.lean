@[expose] public section

open CategoryTheory

namespace FirstOrder.Language

universe u v w w₁ w₂

section ModalLanguage

theorem modalProp_def {P : Type u} {A : Type w} [(modalLanguage P).Structure A] :
    modalProp (P := P) (A := A) = fun p x ↦
      Structure.RelMap (L := modalLanguage P) (modalLanguage.propRel p) ![x] :=
  rfl

end ModalLanguage
end FirstOrder.Language
end
