public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix

open scoped NNReal ENNReal ContDiff BigOperators Matrix.Norms.Operator InnerProductSpace

namespace Papers.arxiv_2411_13788

section BlockMatrices

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
  (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)

lemma kolmogorovDiffMatrix_of_fst_ne_zero {idx₁ idx₂ : KolmogorovIndex m}
    (h : idx₁.1 ≠ 0 ∨ idx₂.1 ≠ 0) : kolmogorovDiffMatrix A₀ idx₁ idx₂ = 0 := by
  rcases h with h₁ | h₂ <;> [simp [kolmogorovDiffMatrix, h₁]; simp [kolmogorovDiffMatrix, h₂]]

end BlockMatrices
end Papers.arxiv_2411_13788
end
