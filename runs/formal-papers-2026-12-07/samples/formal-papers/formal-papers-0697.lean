public section

namespace Papers.arxiv_2301_07590

open MonoidAlgebra

open scoped GroupStarAlgebra Matrix

section RemarkTwo

theorem codiffMap_matrixIdealSubmodule_augIdeal_pow_eq {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (m : ℕ) :
    Submodule.map (codiffMap S) (matrixIdealSubmodule S (augIdeal ℝ G ^ m)) =
      (augIdeal ℝ G ^ (m + 2)).restrictScalars ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact codiffMap_mem_augIdeal_pow S m hξ
  · intro x hx
    obtain ⟨ξ, hξmem, hxrepr⟩ := exists_matrix_repr_of_mem_augIdeal_pow_add_two hS m hx
    refine ⟨Matrix.of ξ, mem_matrixIdealSubmodule_iff.mpr fun s t ↦ hξmem s t, ?_⟩
    simpa only [codiffMap_apply, Matrix.of_apply] using hxrepr.symm

end RemarkTwo
end Papers.arxiv_2301_07590
end
