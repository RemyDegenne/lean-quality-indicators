public section

namespace Papers.arxiv_1808_02943

section Collections

variable {L : Type*} [CompleteLattice L]

lemma IsKernelCollection.sSup_mem {K : Set L} (hK : IsKernelCollection K) {X : Set L}
    (hX : X ⊆ K) : sSup X ∈ K :=
  hK hX

end Collections
end Papers.arxiv_1808_02943
end
