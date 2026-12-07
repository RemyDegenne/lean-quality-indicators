namespace Papers.arxiv_2108_05696

open scoped BigOperators

public section

theorem expanderCC_sign {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 ≤ α) (u v : V) :
    (expanderCC G α hα0).sign u v = decide (G.Adj u v) := by
  rfl

end
end Papers.arxiv_2108_05696
