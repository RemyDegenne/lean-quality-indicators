@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology

@[simp, grind =] theorem fdmaUserRate₁_zero (c : WaveguideConfig) {N : ℕ} (P₁ : ℝ)
    (q : Fin N → ℝ) :
    fdmaUserRate₁ c P₁ 0 q = 0 := by
  simp [fdmaUserRate₁_def]

end Papers.arxiv_2506_14298
end
end
