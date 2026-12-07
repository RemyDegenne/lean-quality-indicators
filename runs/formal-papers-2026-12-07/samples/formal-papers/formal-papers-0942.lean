public section

namespace Papers.arxiv_2109_11396

section BinomPrefixSumAPI

@[simp, grind =]
theorem binomPrefixSum_succ_self (m : ℕ) : binomPrefixSum m (m + 1) = 2 ^ m := by
  rw [binomPrefixSum_succ, binomPrefixSum_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
    add_zero]

end BinomPrefixSumAPI
end Papers.arxiv_2109_11396
end
