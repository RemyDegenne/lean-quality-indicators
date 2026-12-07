public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph

variable {W U V W₁ W₂ U₁ U₂ V₁ V₂ : Type*}

theorem copyCountIntersecting_mono_right [Finite V] (H : SimpleGraph W) (G : SimpleGraph V)
    {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    copyCountIntersecting H G S₁ ≤ copyCountIntersecting H G S₂ :=
  copyCountIntersectingSet_mono_right H G (Finset.coe_subset.mpr hS)

end Papers.arxiv_2012_12646
end
