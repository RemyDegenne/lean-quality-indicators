@[expose] public section

open scoped ContinuousMap unitInterval

namespace MetricGraph

section Subdivision

namespace GraphMap

variable {V₁ E₁ V₂ E₂ : Type*} {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}

theorem isPreconnected_subdivGraph (f : GraphMap G₁ G₂) (hf : f.IsNonCollapsing)
    (hG₁ : G₁.IsPreconnected) : (f.subdivGraph hf).IsPreconnected := by
  have htoInl : ∀ w : f.SubdivVertex, ∃ v : V₁, Nonempty ((f.subdivGraph hf).Walk w (.inl v)) := by
    rintro (v | ⟨e, j⟩)
    · exact ⟨v, ⟨.nil (Sum.inl v)⟩⟩
    · exact ⟨G₁.tgt e, ⟨(subdivSuffixAux f hf e ((f.onEdge e).stepLength - (j.1 + 1)) (j.1 + 1)
        (by have := j.isLt; omega)).cast (subdivChainVertex_inr f e j) rfl⟩⟩
  intro w₁ w₂
  obtain ⟨v₁, ⟨p₁⟩⟩ := htoInl w₁; obtain ⟨v₂, ⟨p₂⟩⟩ := htoInl w₂; obtain ⟨q⟩ := hG₁ v₁ v₂
  exact ⟨p₁.append ((f.subdivLiftWalk hf q).append p₂.reverse)⟩

end GraphMap
end Subdivision
end MetricGraph
end
