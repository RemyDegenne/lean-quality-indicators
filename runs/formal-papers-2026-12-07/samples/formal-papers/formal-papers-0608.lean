@[expose] public section

namespace Papers.arxiv_2110_07689

universe u v w w' w₁ w₂ w₃

section ModalEquivalence

variable {P : Type u} {C : Type v}

lemma modalEquiv_def (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) :
    ModalEquiv M s N t =
      (∀ φ : Formula P C, φ.IsSentence → (Models M s φ ↔ Models N t φ)) := rfl

end ModalEquivalence
end Papers.arxiv_2110_07689
end
