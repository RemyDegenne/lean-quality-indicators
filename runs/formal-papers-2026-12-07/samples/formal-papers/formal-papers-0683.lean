public section

open scoped Function

namespace Papers.arxiv_1810_13312

namespace ZMod

theorem card_zeroProdPairs_eq_sum_gcd (n : ℕ) [NeZero n] :
    Nat.card (Ring.zeroProdPairs (_root_.ZMod n)) = ∑ x : _root_.ZMod n, Nat.gcd x.val n := by
  rw [Ring.card_zeroProdPairs_eq_sum_card_annihilator]
  exact Finset.sum_congr rfl fun x _ ↦ card_annihilator_span_singleton x

end ZMod
end Papers.arxiv_1810_13312
end
