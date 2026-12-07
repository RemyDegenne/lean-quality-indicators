public section

namespace Papers.arxiv_2306_03243

theorem isBorder_swap {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsBorder (Strategy.other ∘ x) i ↔ IsBorder x i := by
  simp [isBorder_iff]

end Papers.arxiv_2306_03243
end
