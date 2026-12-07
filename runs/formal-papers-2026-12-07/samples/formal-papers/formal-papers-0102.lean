public section

open scoped Finset

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph PaperLib.EuclideanSpace

section BcsttGraph

@[simp] theorem bcsttGraphStepCopyEmbedding_apply_inr (n i : ℕ) (a : Fin n)
    (b : Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) :
    bcsttGraphStepCopyEmbedding n i a (.inr b) = .inr (bcsttLiftBox a b) := by rfl

end BcsttGraph
end Papers.arxiv_2301_09493
end
