public section

namespace Papers.arxiv_2606_17796

open Filter Topology

open scoped InnerProduct lp

attribute [local instance] FinDimSubspaceCat.finiteDimensional

@[simp, grind =]
theorem diagTruncL2_apply (N : ℕ) (x : L2NatComplex) (n : ℕ) :
    diagTruncL2 N x n = if n < N then (1 / ((n : ℂ) + 1)) * x n else 0 := by
  exact diagFiniteTruncL2_apply _ 1 zero_le_one harmonic_weight_norm_le_one N x n

end Papers.arxiv_2606_17796
end
