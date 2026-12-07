public section

namespace Papers.arxiv_2512_13760

theorem orderedPartitionCount_mono_left {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (l : ℕ) :
    orderedPartitionCount y₁ l ≤ orderedPartitionCount y₂ l := by
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [mem_orderedPartitionFinset_iff] at hu ⊢
  exact ⟨hu.1, le_trans hu.2 hy⟩

end Papers.arxiv_2512_13760
end
