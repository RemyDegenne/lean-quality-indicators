public section

namespace Papers.arxiv_2401_06095

open Equiv

section BasisPreDiagramStructure

theorem PreDiagram.IsBasisPreDiagram.isSingletonFree_boundaryPartition {n : ℕ} {G : PreDiagram n}
    (hG : G.IsBasisPreDiagram) : IsSingletonFree G.boundaryPartition := by
  rw [isSingletonFree_iff_two_le_card]
  intro B hB; obtain ⟨k, -, rfl⟩ := G.boundaryPartition.part_surjOn hB
  rcases part_boundaryPartition_dichotomy hG k with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, hc⟩ <;> omega

end BasisPreDiagramStructure
end Papers.arxiv_2401_06095
end
