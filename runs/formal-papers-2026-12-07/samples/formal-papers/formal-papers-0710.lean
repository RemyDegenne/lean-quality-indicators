namespace Papers.arxiv_2307_07902

open Filter Topology

open scoped ENNReal

public section

theorem regularizingDomain_top_eq_empty (a : ℕ → ℝ) (ha : slopeLiminf a = ⊥) :
    regularizingDomain a ⊤ = ∅ := by ext t; simp [regularizingDomain_top, ha]

end
end Papers.arxiv_2307_07902
