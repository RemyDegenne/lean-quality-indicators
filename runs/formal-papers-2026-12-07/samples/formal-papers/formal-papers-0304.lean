public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

theorem IsWeakDescentSeq.prefixSeq {n k : ℕ} (hk : k ≤ n) {α : Fin n → ℕ}
    (h : IsWeakDescentSeq α) : IsWeakDescentSeq (arxiv_2406_12610.prefixSeq k hk α) := by
  rw [isWeakDescentSeq_def] at h ⊢
  exact fun i ↦ by
    simpa only [prefixSeq_apply, prefixSeq_prefixSeq] using
      h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

end Papers.arxiv_2406_12610
end
