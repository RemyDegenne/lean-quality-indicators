@[expose] public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

section ExtremalConstruction

theorem halfBipartiteShiftComplement_le_completeEquipartiteGraph (n t : ℕ) :
    halfBipartiteShiftComplement n t ≤ completeEquipartiteGraph 3 n := by
  intro u v hadj
  rw [halfBipartiteShiftComplement_adj] at hadj
  rw [completeEquipartiteGraph_adj]
  intro hfst
  have hu := u.1.isLt
  have hv := v.1.isLt
  have hval : u.1.val = v.1.val := congrArg Fin.val hfst
  rcases hadj with ⟨hmod, -⟩ | ⟨hmod, -⟩ <;> omega

end ExtremalConstruction
end Papers.arxiv_2411_19773
end
