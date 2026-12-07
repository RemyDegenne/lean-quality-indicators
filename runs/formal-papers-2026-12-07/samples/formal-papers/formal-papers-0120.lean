@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2207_02954

section AmplificationMatrix

@[simp] theorem fourierAmpMatrix1D_zero_cfl {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (κ : ℝ) :
    fourierAmpMatrix1D Am1 A0 Ap1 0 κ = 1 := by simp [fourierAmpMatrix1D_def]

end AmplificationMatrix
end Papers.arxiv_2207_02954
end
