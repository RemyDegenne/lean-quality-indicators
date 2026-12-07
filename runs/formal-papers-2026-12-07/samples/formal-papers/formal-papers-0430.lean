public section

namespace Papers.arxiv_2103_02135

open scoped BigOperators

@[simp] theorem wrightTopRows_apply (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (i : Fin m₀) :
    wrightTopRows m₀ l a i = a ⟨i.1, by omega⟩ - (m₀ - 1 - i.1) := by rfl

end Papers.arxiv_2103_02135
end
