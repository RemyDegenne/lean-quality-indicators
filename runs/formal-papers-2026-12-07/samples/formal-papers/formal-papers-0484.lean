@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph

section Theorem44

universe u

@[simp] theorem isoSkeletonStructureSelf_apply {V : Type*} (H : SimpleGraph V)
    (h : ∀ u v : V, H.Adj u v → ¬ StructurallyEquiv H u v) (v : V) :
    isoSkeletonStructureSelf H h v = Quotient.mk (trueTwinSetoid H) v := rfl

end Theorem44
end Papers.arxiv_2011_11839
end
