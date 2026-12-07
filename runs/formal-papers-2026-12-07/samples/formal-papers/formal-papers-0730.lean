public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2207_11473

@[simp, grind =]
theorem mem_orderedUnitSphere_iff {n : ℕ} {lam : Fin n → ℝ} :
    lam ∈ orderedUnitSphere n ↔
      Monotone lam ∧ ∑ i : Fin n, lam i = 0 ∧ ∑ i : Fin n, lam i ^ 2 = (n : ℝ) - 1 := by
  rw [orderedUnitSphere_def]; rfl

end Papers.arxiv_2207_11473
end
end
