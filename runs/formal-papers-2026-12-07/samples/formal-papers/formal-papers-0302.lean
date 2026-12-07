@[expose] public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

namespace CdAttackTree

section General

variable {V : Type*} [Fintype V]

theorem bilpCostObj_nonneg_of_feasible {C : CdAttackTree V} {y : V → ℝ}
    (hy : y ∈ C.detDagFeasibleSet) : 0 ≤ C.bilpCostObj y := by
  rw [bilpCostObj, detDagCostProgram]
  dsimp only
  refine Finset.sum_nonneg fun b _ ↦ ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (hy.1.isUnitIntervalVec b.1).1

end General
end CdAttackTree
end Papers.arxiv_2304_05812
end
