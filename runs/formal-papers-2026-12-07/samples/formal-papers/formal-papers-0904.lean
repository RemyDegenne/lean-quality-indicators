public section

open scoped Finset

namespace Papers.arxiv_2609_14281

open Hypergraph

section BaseLabelAndRestrictedProj

variable {V : Type*}

@[simp]
theorem mem_edgeLabel_iff {P : Fin 4 → Set V} {h : Set V} {v : V} :
    v ∈ edgeLabel P h ↔ v ∈ h ∧ (v ∈ P 2 ∨ v ∈ P 3) := by rfl

end BaseLabelAndRestrictedProj
end Papers.arxiv_2609_14281
end
