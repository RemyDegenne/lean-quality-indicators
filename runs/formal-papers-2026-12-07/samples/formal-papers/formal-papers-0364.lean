public section

namespace Papers.arxiv_2406_18493

universe u v w

@[simp] public theorem arity_arrow {Base : Type u} (σ τ : SimpleType Base) :
    arity (.arrow σ τ) = arity τ + 1 := rfl

end Papers.arxiv_2406_18493
end
