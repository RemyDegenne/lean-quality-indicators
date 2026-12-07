@[expose] public section

namespace Papers.arxiv_1810_10868

open Filter Function Metric Set Topology

section ConcreteNonlinearWitness

theorem orderDiffXi_nonneg_trans (a b c : ℝ) (hab : 0 ≤ orderDiffXi a b)
    (hbc : 0 ≤ orderDiffXi b c) : 0 ≤ orderDiffXi a c := by
  simp only [orderDiffXi_apply] at hab hbc ⊢; linarith

end ConcreteNonlinearWitness
end Papers.arxiv_1810_10868
end
