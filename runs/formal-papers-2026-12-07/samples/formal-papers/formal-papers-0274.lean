public section

noncomputable section

namespace Papers.arxiv_2310_07541

open Complex InnerProductSpace Laplacian Matrix Polynomial Polynomial.Chebyshev

open scoped ComplexConjugate Polynomial Topology

@[simp, grind =] theorem annularChebEval_apply (ρ : ℝ) {K : ℕ} (c : Fin K → ℝ) (r : ℝ) :
    annularChebEval ρ c r = ∑ j : Fin K, c j * (T ℝ j.1).eval (annularChebCoord ρ r) := by rfl

end Papers.arxiv_2310_07541
end
end
