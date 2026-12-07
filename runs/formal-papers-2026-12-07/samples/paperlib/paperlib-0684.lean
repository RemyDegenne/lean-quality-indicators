public section

universe u v w

open scoped FirstOrder

namespace PaperLib

namespace RelationAlgebra

open _root_.FirstOrder _root_.FirstOrder.Language

theorem isFinitelyRepresentable_of_embedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} [Finite X]
    (f : M ↪[reductLang τ] FullRelAlgebra X) :
    IsFinitelyRepresentable τ M :=
  isFinitelyRepresentable_of_equiv_embedding
    ((EquivRelAlgebra.univReductEquiv τ X).toEmbedding.comp f)

end RelationAlgebra
end PaperLib
end
