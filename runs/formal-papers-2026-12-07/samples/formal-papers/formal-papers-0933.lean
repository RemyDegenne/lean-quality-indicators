public section

namespace Papers.arxiv_2202_10738

open Filter

open scoped ENNReal Topology

@[simp, grind =]
theorem ncfFinEval_cons (b₀ : ℤ) (b₁ : ℕ) (rest : List ℕ) :
    ncfFinEval b₀ (b₁ :: rest) = (b₀ : ℝ) - (ncfFinEval (b₁ : ℤ) rest)⁻¹ := by
  rfl

end Papers.arxiv_2202_10738
end
