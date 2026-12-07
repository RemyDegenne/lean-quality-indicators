public section

namespace Papers.arxiv_2012_04093

@[simp]
theorem HereditaryTree.evalTerms_nil (w₀ n : ℕ) [Fact (2 ≤ w₀)] (acc : NatLevel w₀ n) :
    HereditaryTree.evalTerms w₀ n acc [] = acc := by rfl

end Papers.arxiv_2012_04093
end
