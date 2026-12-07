namespace Papers.arxiv_2606_12529

open Complex Filter Finset MeasureTheory Set

open scoped Topology BigOperators ENNReal

public section

@[simp] theorem shiftedBorelTerm_apply (μ : ℂ) (a : ℕ → ℂ) (n : ℕ) (ξ : ℂ) :
    shiftedBorelTerm μ a n ξ = a n * ξ ^ ((n : ℂ) - μ - 1) / Complex.Gamma ((n : ℂ) - μ) := by rfl

end
end Papers.arxiv_2606_12529
