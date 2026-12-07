public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

section SubvarietyCharacterizations

variable {X : Type*} [QuantumWajsbergAlgebra X]

theorem exists_complOrthomodularLattice_iff_omlCenterSet_eq_univ :
    (∃ L : ComplOrthomodularLattice X,
      (∀ x y : X, @Max.max X L.toMax x y = cupL x y) ∧
      (∀ x y : X, @Min.min X L.toMin x y = capL x y) ∧
      (∀ x : X, @Compl.compl X L.toCompl x = bCompl x) ∧
      @Bot.bot X L.toBot = 0 ∧ @Top.top X L.toTop = 1) ↔
      omlCenterSet X = Set.univ := by
  constructor
  · rintro ⟨L, hsup, -, -, -, -⟩
    rw [omlCenterSet_eq_univ_iff]
    intro x
    rw [← cupL_def, ← hsup x x, @sup_idem X L.toSemilatticeSup x]
  · intro h
    exact ⟨toComplOrthomodularLatticeOfOmlCenterSetEqUniv h,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩

end SubvarietyCharacterizations
end Papers.arxiv_2311_02483
end
