@[expose] public section

namespace Papers.arxiv_2505_09030

section MpcFeasibility

@[simp, grind =]
lemma arbitrageRawRollout_zero {H : ℕ} (δ q₀ b₀ : ℝ) (u : Fin H → ℝ) :
    arbitrageRawRollout δ q₀ b₀ u 0 = q₀ := rfl

end MpcFeasibility
end Papers.arxiv_2505_09030
end
