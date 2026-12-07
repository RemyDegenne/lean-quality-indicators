public section

namespace Papers.arxiv_2302_09028

open MeasureTheory

section UniversalTTree

theorem exists_universalBlueGraph_cliqueNum_le (t ω N : ℕ) (hω : 1 ≤ ω) :
    ∃ (n : ℕ) (B : SimpleGraph (Fin n)),
      B.IsPartialTTree t ∧ B.cliqueNum ≤ ω ∧
        ∀ k : ℝ, B.fractionalChromaticNumber ≤ k →
          AliceHasWinningStrategy t ω N (Set.Ioo 0 k) := by
  obtain ⟨n, B, hpt, hcf, hwin⟩ := exists_universalBlueGraph t ω N hω
  exact ⟨n, B, hpt, cliqueNum_le_of_cliqueFree_succ hcf, hwin⟩

end UniversalTTree
end Papers.arxiv_2302_09028
end
