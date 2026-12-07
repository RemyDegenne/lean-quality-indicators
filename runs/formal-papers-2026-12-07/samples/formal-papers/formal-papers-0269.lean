@[expose] public section

namespace Papers.arxiv_2503_17774

open PaperLib

open scoped Matrix

theorem range_compactSVDLeftCols_eq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) :
    LinearMap.range (compactSVDLeftCols X).mulVecLin = LinearMap.range X.mulVecLin := by
  obtain ⟨V, σ, hSVD⟩ := exists_isUnitaryReducedSVD_compactSVDLeftCols X
  exact Matrix.range_U_eq_range_of_isUnitaryReducedSVD hSVD

end Papers.arxiv_2503_17774
end
