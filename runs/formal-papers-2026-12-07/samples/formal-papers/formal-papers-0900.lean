public section

namespace Papers.arxiv_2506_20188

open FiniteElement

open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq

attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq

section BarycentricDualElements

theorem dualP1BasisGen_eval (i j : Fin 5) :
    dualP1BasisGen j (dualP1Nodes i) = if i = j then 1 else 0 := by
  have hnode : ∀ k : Fin 5, dualP1Nodes k = baryStarVert ⟨k.1, by omega⟩ := fun k ↦ by
    fin_cases k <;> rfl
  rw [hnode i]; fin_cases i <;> fin_cases j <;> simp [dualP1BasisGen, baryStarHat_eval]

end BarycentricDualElements
end Papers.arxiv_2506_20188
end
