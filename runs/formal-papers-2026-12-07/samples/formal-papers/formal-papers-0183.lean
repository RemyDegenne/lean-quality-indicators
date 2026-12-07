public section

namespace Papers.arxiv_2608_14712

open Filter MeasureTheory ProbabilityTheory

open scoped InnerProductSpace Topology NNReal ENNReal

@[simp] theorem isUniqueClosestPair02_iff {α : Type*} (δ : α → α → ℝ) (p q r : α) :
    IsUniqueClosestPair02 δ p q r ↔ δ p r < δ p q ∧ δ p r < δ q r := by rw [IsUniqueClosestPair02]

end Papers.arxiv_2608_14712
end
