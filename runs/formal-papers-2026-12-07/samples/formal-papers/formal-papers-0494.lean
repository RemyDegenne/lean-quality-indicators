public section

open Set

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

section BlockOperators

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

@[simp]
theorem qOp_apply [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ)
    (P M : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)) (z : WithLp 2 (H × G)) :
    qOp K γ P M z = M.adjoint ((phiK K γ - P) (M z)) := by
  rfl

end BlockOperators
end Papers.arxiv_2510_00437
end
