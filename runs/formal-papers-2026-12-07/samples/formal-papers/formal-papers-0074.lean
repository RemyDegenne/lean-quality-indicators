public section

namespace Papers.arxiv_2310_20257

theorem strictMono_blockEnd {R : ℕ} (hR : 1 ≤ R) : StrictMono (blockEnd R) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [blockEnd_succ]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos hR)

end Papers.arxiv_2310_20257
end
