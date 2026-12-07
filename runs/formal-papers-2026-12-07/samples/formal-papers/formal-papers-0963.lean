@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology

open scoped Nat

section Lemma3Errata

theorem lemma3_unionEdgeAlpha_not_invariant :
    ∃ (C : Config 2 4) (op₁ op₂ : Fin 4 → Fin 4 → Fin 4),
      C.IsDisjoint ∧ C.Realizes op₁ ∧ C.Realizes op₂ ∧
        unionEdgeAlpha op₁ C = 2 ∧ unionEdgeAlpha op₂ C = 4 := by
  have hreal₂ : exConfig4.Realizes exOp2 := fun D hD ↦ by
    change HasProperType exOp2 D 0
    simp only [exConfig4, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact hasProperType_one_of_eq exOp2 0 1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hasProperType_one_of_eq exOp2 2 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  have hbi₂ : (exConfig4.edges.biUnion fun D ↦ opImage exOp2 D) = Finset.univ := by
    ext z; simp only [Finset.mem_biUnion, exConfig4, Finset.mem_insert,
      Finset.mem_singleton, mem_opImage_iff, Finset.mem_univ, iff_true]; fin_cases z <;> decide
  exact ⟨exConfig4, exOp1, exOp2, exConfig4_isDisjoint, exConfig4_realizes_exOp1, hreal₂,
    exConfig4_unionEdgeAlpha_exOp1,
    by rw [unionEdgeAlpha_def, hbi₂, Finset.card_univ, Fintype.card_fin]⟩

end Lemma3Errata
end Papers.arxiv_2407_16766
end
