public section

open MeasureTheory ProbabilityTheory

open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_1911_01918

section LinearEstimators

variable {d : ℕ}

lemma lmmseMatrix_def (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    lmmseMatrix τ σnSq R = τ • (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := rfl

end LinearEstimators
end Papers.arxiv_1911_01918
end
