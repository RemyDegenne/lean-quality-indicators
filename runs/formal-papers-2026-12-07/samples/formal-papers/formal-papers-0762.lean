@[expose] public section

namespace Papers.arxiv_2412_09183

open scoped Matrix

noncomputable section

theorem performanceProfile_eq_zero_of_forall_eq_top {P S : Type*} [Fintype P]
    {M : P → S → ENNReal} {s : S} (hfail : ∀ p : P, M p s = ⊤) {α : ENNReal} (hα : α ≠ ⊤) :
    performanceProfile M s α = 0 := by
  refine le_antisymm ((performanceProfile_le_solved_fraction M s hα).trans_eq ?_)
    (performanceProfile_nonneg M s α)
  classical
  rw [show (Finset.univ.filter fun p : P ↦ M p s ≠ ⊤) = ∅ by ext p; simp [hfail p]]; simp

end
end Papers.arxiv_2412_09183
end
