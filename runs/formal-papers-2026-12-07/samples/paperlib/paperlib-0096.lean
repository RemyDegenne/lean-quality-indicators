@[expose] public section

open Set.Notation

namespace SimpleGraph

variable {V W : Type*} {G H : SimpleGraph V} {k : ℕ∞}

theorem IsFragment.isVertexConnected_cliqueComplete_induce {S F : Set V}
    (hF : G.IsFragment S F) :
    ((G.cliqueComplete S).induce (F ∪ S)).IsVertexConnected G.vertexConnectivity := by
  refine isVertexConnected_iff.2 ⟨?_, fun T hT ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, Set.encard_union_eq hF.1.1, hF.2, add_comm F.encard]
    exact add_le_add le_rfl (Set.one_le_encard_iff_nonempty.2 hF.1.2.1)
  · by_contra hnp
    have hT' : (Subtype.val '' T).encard < S.encard := by
      rwa [Subtype.val_injective.encard_image, hF.2]
    have ⟨s₀, hs₀S, hs₀T⟩ : ∃ s₀ ∈ S, s₀ ∉ Subtype.val '' T := by
      by_contra! hsub; exact hT'.not_ge (Set.encard_le_encard hsub)
    obtain ⟨A, hA, -⟩ :=
      exists_semifragment_subset_of_not_preconnected_cliqueComplete hF.1 hs₀S hs₀T hnp
    have hle := hA.isVertexCut.vertexConnectivity_le
    rw [Subtype.val_injective.encard_image] at hle
    exact hT.not_ge hle

end SimpleGraph
end
