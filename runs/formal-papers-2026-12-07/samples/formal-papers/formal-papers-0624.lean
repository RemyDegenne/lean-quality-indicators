@[expose] public section

namespace Papers.arxiv_2404_06136

open Filter Finset

namespace DiscountedMDP

section PolicyIteration

variable {S A : Type*} [Fintype S] [Fintype A]

@[simp]
theorem piPolicy_succ [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) (k : ℕ) :
    M.piPolicy V_tilde (k + 1) = M.greedyPolicy (M.policyCost (M.piPolicy V_tilde k)) := rfl

end PolicyIteration
end DiscountedMDP
end Papers.arxiv_2404_06136
end
