public section

namespace Papers.arxiv_2112_12360

section Combinatorics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_puncturedOverlapSet_iff_mem_puncturedNbhd {M : ι → Finset ι} {i r : ι} :
    r ∈ puncturedOverlapSet M i ↔ i ∈ puncturedNbhd M r := by
  simp only [mem_puncturedOverlapSet, mem_puncturedNbhd]
  exact ⟨fun ⟨hri, hir⟩ => ⟨hri.symm, hir⟩, fun ⟨hir_ne, hir⟩ => ⟨hir_ne.symm, hir⟩⟩

end Combinatorics
end Papers.arxiv_2112_12360
end
