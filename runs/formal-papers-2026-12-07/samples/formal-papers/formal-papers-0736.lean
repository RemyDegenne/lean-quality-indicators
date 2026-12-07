public section

namespace Papers.arxiv_2610_03327

open Set SymbolicDynamics.FullShift

theorem eq_of_isSelfAdmissibleRight_of_omegaSpace_eq {b₁ b₂ : ℕ → Sym}
    (hb₁ : IsSelfAdmissibleRight b₁) (hb₂ : IsSelfAdmissibleRight b₂)
    (heq : omegaSpace ellZero b₁ = omegaSpace ellZero b₂) : b₁ = b₂ :=
  eq_of_mem_omegaSpace_right_of_omegaSpace_eq ellZero_zero hb₁.1 hb₂.1 hb₁.2 hb₂.2 heq

end Papers.arxiv_2610_03327
end
