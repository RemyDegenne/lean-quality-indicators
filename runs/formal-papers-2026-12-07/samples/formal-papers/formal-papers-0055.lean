@[expose] public section

namespace Papers.arxiv_2003_12761

open scoped BigOperators Matrix Matrix.Norms.Operator

section Boundedness

theorem imexSeq_succ (γ ν τ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G_seq : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) (n : ℕ) :
    imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ (n + 1) = (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ *
      (imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ n +
        τ • quadOp W S L_x L_ξ n_ξ n_x (imexSeq γ ν τ L_x L_ξ n_ξ n_x W S G_seq V₀ n) +
        τ • G_seq n) := rfl

end Boundedness
end Papers.arxiv_2003_12761
end
